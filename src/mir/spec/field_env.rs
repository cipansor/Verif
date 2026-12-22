//! What a contract may name besides an argument: fields, lengths, elements, payloads.

use crate::mir::parse::{Const, Ty, USIZE_WIDTH};
use crate::mir::spec::args::ArgRename;
use crate::mir::spec::contract::{IndexBound, MAX_INDEX_CHAIN};
use crate::mir::spec::layout::{
    EnumDef, StructDef, enum_in_scope, ret_enum_def, std_enum_def, struct_lookup,
};
use crate::mir::spec::rewrite::{NestedWalk, longest_dotted_run};
use crate::smt;
use crate::smt::Var;
use std::collections::{BTreeMap, BTreeSet};

/// An array-typed field a contract may subscript: `o.a` in `o.a[0]`. The chain is the MIR
/// projection from the argument's base local to the array, so the executor can key the
/// element by the same path the body's write lands on.
#[derive(Clone, Debug)]
pub struct PathElem {
    /// The argument name, used to build the element's mangled variable name.
    pub arg: String,
    /// The local the argument is bound to.
    pub local: u32,
    /// The field chain from the local to the array (`[0]` for the first field).
    pub chain: Vec<u32>,
    /// The element width in bits.
    pub elem_w: u8,
    /// Whether the element is signed.
    pub elem_signed: bool,
    /// The array's length, so an index past it is refused rather than bound.
    pub len: u64,
}

/// The fields a contract may name, resolved to symbolic variables.
///
/// A contract writes `c.lo`, but the expression language knows only flat
/// identifiers. Rather than grow the grammar with a projection operator, each
/// readable field is *rewritten* to a mangled identifier (`c.lo` → `c__f0`) and
/// bound to a variable of the field's own width and signedness. The grammar stays
/// a comparison of arithmetic expressions over names, and the projection is a
/// binding decision made before parsing — one place, not one per operator.
///
/// The rewrite is textual and runs on the whole contract, so it must not fire
/// inside a longer identifier: `xs.len()` is handled separately (a length is a
/// property of the argument, not a field), and `myc.lo` must not match `c.lo`.
/// The scanner is therefore token-aware rather than a `replace`.
#[derive(Clone, Debug, Default)]
pub struct FieldEnv {
    /// Mangled name → the variable standing for that field.
    pub vars: BTreeMap<String, Var>,
    /// Which mangled names are signed, for comparison signedness.
    pub signed: BTreeSet<String>,
    /// `arg.field` → mangled name, so the rewrite can be driven by what actually
    /// exists rather than by a pattern.
    pub paths: BTreeMap<String, String>,
    /// A *nested* field path, keyed by the exact source spelling the contract
    /// writes (`o.i.v`) → the mangled name it is rewritten to.
    ///
    /// A single field is a property of the argument (`arg.field`), but a nested
    /// path is a property of the *path*: `o.i.v` and `o.i.w` share the outer
    /// projection `o.i` and differ only in the inner field. So the binding is
    /// keyed by the whole dotted spelling, and the rewrite matches the longest
    /// prefix that exists. The key is the source spelling because that is what the
    /// scanner has in hand; the value is the variable the path names, seeded into
    /// the executor's `nested` store under the same projection chain, so the
    /// contract's `o.i.v` and the body's `(((*_1).0).0)` are one input rather than
    /// two that look alike.
    pub nested_paths: BTreeMap<String, String>,
    /// The argument names that are aggregates *with a readable layout*, used only
    /// to *diagnose* a nested path that walks off the layout: `o.i` where `i` is a
    /// scalar, or `o.nope.v`. A name here that is followed by a dotted path with no
    /// binding gets a message naming the segment rather than a parser error about
    /// the `.` it cannot reduce.
    pub aggregate_args: BTreeSet<String>,
    /// The argument names known to be aggregates. Used only to *diagnose*: a
    /// contract naming `c.lo` where `c` is a struct but `lo` is not a field gets
    /// "unknown field `lo`" rather than a parser error about the `.` it cannot
    /// reduce. Both refuse; one says why.
    pub known_args: BTreeSet<String>,
    /// The first variable slot this environment may use. It is one past the
    /// highest local the function declares, so a field variable can never take an
    /// index a local already holds.
    ///
    /// A *fixed* base would be a soundness assumption about the input ("no
    /// function has 200 locals"). Two variables at one index is not a missing
    /// proof but a wrong one, so the base is derived from the function instead of
    /// assumed about it. If the fields do not fit below `MAX_VARS`, the field is
    /// refused rather than aliased.
    pub(super) base: u32,
    /// How many fields have been bound, which is also the next variable slot.
    next_slot: u32,
    /// Base slot for `ret.N` bindings, so they cannot collide with argument
    /// field slots. The return value's own variable is allocated by the caller
    /// (it is a real local), so only the *projections* get slots here.
    next_ret_slot: u32,
    /// `(local, field index, variable)` for each bound field.
    ///
    /// The executor reads `_1.0` out of its own `fields` map, so the *same*
    /// variable the contract names as `c.lo` has to be seeded there under
    /// `(_1, 0)`. If the two disagreed, the contract would be about one symbolic
    /// input and the body about another, and every proof would be vacuous in the
    /// direction that matters. These seeds are how the two are made to agree by
    /// construction rather than by convention.
    /// The `bool` is the field's signedness, carried here so the executor can
    /// build a `Val::Sym` that *knows* its sign. A seed without one would force
    /// the executor to guess, which is the bug class this closes.
    pub seeds: Vec<(u32, u32, Var, bool)>,
    /// `(local, projection chain, variable, signed)` for each *nested* path a
    /// contract names, so the executor's nested store holds the same variable the
    /// contract's `o.i.v` was rewritten to.
    ///
    /// The chain is the MIR projection from the argument's base local: for `o.i.v`
    /// it is `[Field(0), Field(0)]`, and the executor seeds `((local, 0), 0)`. The
    /// chain is stored rather than a single index because a nested path is a walk,
    /// not a field: the executor has to place the value at the *end* of the walk,
    /// and the walk's shape is what makes `o.i.v` a different input from `o.j.v`.
    pub nested_seeds: Vec<(u32, Vec<u32>, Var, bool)>,
    /// `(local, fixed length)` for each *array* argument, so the executor can
    /// enumerate the domain a symbolic subscript needs. A slice has no entry:
    /// there is no fixed domain, so its `xs[i]` stays refused.
    pub array_lens: Vec<(u32, u64)>,
    /// `(local, length variable, element width)` for each slice or array
    /// argument.
    ///
    /// A slice has no length in its type, so the length is a symbolic input, and
    /// `xs.len()` in a contract and `PtrMetadata(_1)` in the body must name the
    /// same one. An array's length *is* in its type, so there it is the constant
    /// `N`, and the contract's `a.len()` and the body's `const N_usize` agree by
    /// being the same word. This is the indexed analogue of `seeds`.
    pub len_seeds: Vec<(u32, Var, u8, bool)>,
    /// `(local, index, element variable)` for each slice or array element the
    /// contract names. The body's `(*_1)[0]` reads the same variable, so `xs[0]`
    /// in a contract and `xs[0]` in the body are one value, not two that look
    /// alike.
    pub elem_seeds: Vec<(u32, u64, Var, bool)>,
    /// `(local, field chain, index, variable, signed)` for each element of an array
    /// reached through a *field path* (`o.a[0]`) that a contract names.
    ///
    /// Separate from [`elem_seeds`](Self::elem_seeds) because the executor keys these by the
    /// whole path: `o.a[0]` and `o.b[0]` are different words, and a store keyed by the local
    /// and index alone would collide them.
    pub path_elem_seeds: Vec<(u32, Vec<u32>, u64, Var, bool)>,
    /// `(local, field chain, length variable)` for each *slice- or `str`-typed
    /// field* of a struct argument, so `self.slice.len()` is a value.
    ///
    /// Nothing else in the model can supply it: the dump prints the field's type
    /// (`&[u8]`) and never a length, and the length is not part of the type. It is
    /// therefore a fresh `usize` input, exactly as a top-level slice argument's
    /// length is -- an arbitrary value of that type, which is the sound reading.
    ///
    /// Only an *immutable-length* field is bound: `&[T]`, `&mut [T]` and `&str`.
    /// A `Vec`/`String` field is deliberately excluded, because its length is
    /// *mutable* (`push` grows it) and the store that tracks a container's length
    /// is keyed by a local, not by a path -- a field length bound here would go
    /// stale after a `push` and read a wrong value rather than an unknown one.
    pub path_len_seeds: Vec<(u32, Vec<u32>, Var)>,
    /// `path -> array-field layout` for every array-typed field a contract may subscript
    /// (`o.a` in `o.a[0]`): the argument name, the local, the field chain to the array, the
    /// element width and signedness, and the array's length.
    pub path_elem_types: BTreeMap<String, PathElem>,
    /// `(local, tag variable, tag width, discriminants)` for each enum-typed
    /// argument.
    ///
    /// An enum argument has no bit width of its own, but its *tag* does, and the
    /// tag is the only thing a contract can say about an enum without naming a
    /// variant. It is a symbolic input whose domain is the set of variant
    /// discriminants — a fact about the type, so the run may assume it. The
    /// discriminants travel with the seed rather than a variant count, because
    /// `tag < count` is only the same domain when the numbering is `0..count`,
    /// which an explicit discriminant (`B = 3`) breaks. Seeding the tag here is
    /// what makes the contract's `m` and the body's `discriminant(_1)` one
    /// variable.
    pub tag_seeds: Vec<(u32, Var, u8, Vec<u64>)>,
    /// `(local, variant, variable, width, signed)` for each variant payload.
    ///
    /// A payload is a symbolic input like any other: the frontend cannot know what
    /// the caller put in it, so assuming a relation would be unsound. Seeding it
    /// means the body's `((_1 as Data).0)` and a contract's `m.Data` name one
    /// variable rather than two that look alike.
    pub payload_seeds: Vec<(u32, u64, Var, u8, bool)>,
    /// `(local, field index, tag variable, tag width, discriminants)` for each
    /// *enum-typed field* of a struct argument.
    ///
    /// A field's tag is an input like any other: the caller chose which variant
    /// the field holds. Binding it is what makes `match c.op` decidable -- without
    /// it the field read was `Unknown`, the `switchInt` on its discriminant
    /// reported "unmodelled switch discriminant", and every function that matched
    /// on a struct field was undecided (`semver`: 89 of 93 functions).
    ///
    /// The discriminants travel with the seed so the executor can assume exactly
    /// the tag's domain, the same rule [`tag_seeds`](Self::tag_seeds) follows for
    /// an enum *argument*.
    pub field_tag_seeds: Vec<(u32, u32, Var, u8, Vec<u64>)>,
    /// `Enum::Variant` → `(discriminant, tag width)`, so a contract can write
    /// `m == Mode::Idle` and have it mean the tag equals that variant's index.
    /// A name not in here is refused, which keeps a misspelled variant from being
    /// read as an unrelated integer.
    pub variant_consts: BTreeMap<String, (u64, u8)>,
    /// Named `const` items, name → the value rustc printed for them.
    ///
    /// A contract may name a constant the way the body does (`requires: x <=
    /// LIMIT`), and the name has to resolve to the same value the body reads at its
    /// use site. This is the *same table* the executor folds a body's `const LIMIT`
    /// from (`MirProgram::consts`), so the contract and the body cannot disagree:
    /// there is one value, read once by rustc.
    ///
    /// A name that is *not* here is refused rather than guessed at, which keeps a
    /// misspelled constant from being read as an argument that does not exist, or
    /// as zero. Only a constant whose printed body is a literal is in the table, so
    /// a constant built by an expression is refused too -- its value is in its own
    /// body, not in a declaration the reader can fold.
    pub consts: BTreeMap<String, Const>,
    /// `arg.Variant` → the mangled payload name, so a contract can name a payload
    /// the way the body's downcast reads it.
    pub payload_paths: BTreeMap<String, String>,
    /// The names of enum-typed arguments, for diagnostics: a contract naming
    /// `m.Nope` where `Nope` is not a variant gets a message about the variant.
    pub enum_args: BTreeSet<String>,
    /// `(tag variable, success discriminant, failure discriminant)` for an
    /// enum-returning function, so a contract can write `ret.is_ok()` /
    /// `ret.is_some()` / `ret.is_err()` / `ret.is_none()`.
    ///
    /// Kept apart from the bare `ret` binding on purpose: the *tag* is a value, but
    /// it is not the enum's value, so a bare `ret <= n` on an enum return stays a
    /// refusal (the return has no single word) rather than silently comparing the
    /// discriminant. Only the four methods -- which say what they test -- read the
    /// tag.
    pub ret_enum_tags: Option<(Var, u64, u64)>,
    /// `ret.<Variant>` → the discriminant the payload belongs to, so a contract
    /// clause that names a return payload is guarded on the tag.
    ///
    /// Keyed by the *mangled* variable name the rewrite emits (`ret__v_Ok`), because
    /// that is what the parser sees once `rewrite_fields` has run. A payload exists
    /// only on the variant's paths, so the parser wraps the clause containing it in
    /// `tag == discriminant` -- the guard travels with the *binding*, not with the
    /// spelling, so a contract that mentions `ret.Ok` anywhere gets the same
    /// treatment.
    pub ret_payload_guards: BTreeMap<String, (Var, u64)>,
    /// Indexed arguments (slices and arrays): name → (local, element width, the
    /// array's fixed length if it is one), so a contract's `xs.len()` and `xs[0]`
    /// can be bound without the IR's `Ty` in hand.
    ///
    /// The length is `Some(n)` for an array and `None` for a slice, which is what
    /// lets a contract naming `a[9]` on a `[u8; 4]` be refused as out of range
    /// rather than bound to a fresh variable for an element that does not exist.
    indexed: BTreeMap<String, (u32, u8, Option<u64>, bool)>,
    /// `arg -> index variable` for an array argument a contract subscripts with a
    /// *symbolic* index (`a[i]`).
    ///
    /// An array has a finite domain, so a symbolic subscript can be *modelled*
    /// rather than refused: `a[i]` becomes the ite chain over `0..N`, which is
    /// exact. The index variable is a fresh input, and the chain is built by the
    /// parser from the element variables in [`elem_seeds`](Self::elem_seeds) so
    /// the contract's `a[i]` and the body's `a[i]` are the same expression.
    ///
    /// A *slice* gets no entry: its length is a symbolic input, so there is no
    /// finite domain to enumerate and `xs[i]` stays a refusal. That is the honest
    /// boundary -- an array's length is in its type, a slice's is not.
    sym_index: BTreeMap<String, Var>,
    /// `arg -> every index spelling` for an array a contract subscripts
    /// symbolically, so the rewrite can tell `a[i]` (which has a chain) from
    /// `a[j]` (which does not) instead of rewriting both to the same chain.
    ///
    /// A *set*, not one name: one index variable can be spelled more than once —
    /// `a[i]` and `a[k]` where `let k = i`, or the same name twice — and every
    /// spelling of the bound index names the same element, so every spelling has
    /// to rewrite to the same chain. Keeping only the first left the second
    /// subscript unrewritten and the whole contract unreadable, which skipped a
    /// function that should have verified.
    pub(super) sym_index_names: BTreeMap<String, BTreeSet<String>>,
    /// `arg -> the ite chain` for an array a contract subscripts symbolically.
    ///
    /// Built once by [`bind_sym_index`](Self::bind_sym_index) from the element
    /// variables, so the rewrite can replace `a[i]` with a *name* the parser
    /// resolves, and the chain is the same term every time it is used. An array
    /// argument has no variable of its own (its type has no bit width), so
    /// without this the parser would refuse `a` as an unknown name.
    sym_chain: BTreeMap<String, Var>,
    /// `arg -> the bound its chain is valid under` for an array or slice a
    /// contract subscripts symbolically.
    ///
    /// An array's bound is its type length; a slice's is its length *variable*,
    /// which is symbolic, so the chain is exact only under `len <=
    /// MAX_INDEX_CHAIN`. The caller turns this into the obligations the
    /// precondition must establish, and the executor takes the same bound so its
    /// own chain covers the same range the contract's does.
    sym_bound: BTreeMap<String, IndexBound>,
    /// Every *source* name in scope: the argument names.
    ///
    /// The bindings above are named by mangling (`a__len`, `c__f0`,
    /// `a__chain`), and those names are handed to the parser alongside the
    /// arguments. If a real argument happens to be called `a__chain`, the
    /// generated binding would shadow it: `eval_requires` extends the argument
    /// names with the generated ones, so the later insert wins and a contract
    /// naming that argument silently reads the array's chain instead. That is a
    /// false proof, not a parse error. Every generated name is therefore checked
    /// against this set before it is inserted, and the binding is refused rather
    /// than allowed to shadow an argument.
    declared: BTreeSet<String>,
}

impl FieldEnv {
    /// An environment carrying only a `const` table, for evaluating a contract
    /// that names a constant but binds no fields.
    ///
    /// A constant's value does not depend on the call site, so the table is the
    /// entry state's, not a fresh one; this is the constructor for the places
    /// (a recursive call) that need the constants without the field bindings.
    pub fn with_consts(consts: BTreeMap<String, Const>) -> FieldEnv {
        FieldEnv { consts, ..FieldEnv::default() }
    }

    /// Whether `name` may be introduced as a generated binding.
    ///
    /// It may not when a *source* name already holds it: the generated binding is
    /// inserted after the arguments when a contract is parsed, so a collision
    /// would let the generated value shadow the argument and a contract naming
    /// that argument would be checked against the wrong input.
    fn name_is_free(&self, name: &str) -> bool {
        !self.declared.contains(name)
    }

    /// Bind a field of an argument to a variable.
    ///
    /// The slot is handed out sequentially, not derived from a hash of the path.
    /// A hash can collide, and two fields sharing a variable is not a missing
    /// proof but a *wrong* one — `c.lo <= c.hi` would become `x <= x`. A counter
    /// cannot collide, so there is nothing to argue about.
    pub fn bind(&mut self, local: u32, arg: &str, field: &str, index: u32, ty: &Ty) -> Option<()> {
        self.bind_bits(local, arg, field, index, ty.width()?, ty.is_signed())
    }

    /// Record that `name` is an aggregate argument, so a contract naming a field
    /// it does not have gets a message about the field rather than about the dot.
    pub fn declare_arg(&mut self, name: &str) {
        self.known_args.insert(name.to_string());
        self.declared.insert(name.to_string());
    }

    /// `bind` by width and signedness, for callers outside the crate that
    /// cannot name the IR's `Ty`.
    ///
    /// This is the primitive; `bind` is the typed wrapper. Keeping the IR
    /// internal is deliberate (see the module docs), so the public entry point
    /// takes a width rather than a `Ty` and does not leak the parse tree.
    pub fn bind_bits(
        &mut self,
        local: u32,
        arg: &str,
        field: &str,
        index: u32,
        w: u8,
        signed: bool,
    ) -> Option<()> {
        if !(1..=64).contains(&w) {
            return None;
        }
        // A field is a distinct symbolic input from the argument's own variable.
        // `var_named` keys on the *local index*, so a field needs an index no
        // local of this function can use; the base is past the range rustc prints
        // for these corpora and `var_named` refuses anything at or above
        // `MAX_VARS`, which keeps a very large field count a refusal rather than
        // an alias.
        let slot = self.base + self.next_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        let mangled = format!("{arg}__f{index}");
        if !self.name_is_free(&mangled) {
            return None;
        }
        self.next_slot += 1;
        let v = smt::var_named(slot, w);
        self.vars.insert(mangled.clone(), v);
        self.seeds.push((local, index, v, signed));
        if signed {
            self.signed.insert(mangled.clone());
        }
        self.paths.insert(format!("{arg}.{field}"), mangled);
        self.known_args.insert(arg.to_string());
        Some(())
    }

    /// Bind a *nested* field path (`o.i.v`) to a fresh variable of the leaf
    /// field's width and signedness.
    ///
    /// `chain` is the MIR projection from the argument's base local to the leaf:
    /// for `o.i.v` it is `[0, 0]`, and the executor seeds the value at
    /// `((local, 0), 0)`. The whole chain is the identity of the input, because
    /// `o.i.v` and `o.j.v` are different words: the mangled name is derived from
    /// the chain, not from the leaf name, so the two cannot collide even though
    /// both end in `.v`.
    ///
    /// Every intermediate segment must itself be a *struct or tuple* with a
    /// readable layout. A segment that is a scalar, a reference, or an unknown
    /// type stops the walk, and the path is refused -- binding a fabricated word
    /// for `o.i` where `i` is a `u8` would let a contract about a field that does
    /// not exist be proved.
    pub fn bind_nested(
        &mut self,
        local: u32,
        arg: &str,
        path: &str,
        chain: &[u32],
        ty: &Ty,
    ) -> Option<()> {
        let w = ty.width()?;
        let slot = self.base + self.next_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        // The mangled name is the chain, so `o.i.v` and `o.j.v` differ even though
        // they share the leaf name. `__n` marks it as nested, keeping it distinct
        // from the single-field `__f` form for the same local.
        let mangled = format!(
            "{arg}__n{}",
            chain.iter().map(|i| i.to_string()).collect::<Vec<_>>().join("_")
        );
        if !self.name_is_free(&mangled) {
            return None;
        }
        self.next_slot += 1;
        let v = smt::var_named(slot, w);
        self.vars.insert(mangled.clone(), v);
        if ty.is_signed() {
            self.signed.insert(mangled.clone());
        }
        self.nested_seeds.push((local, chain.to_vec(), v, ty.is_signed()));
        self.nested_paths.insert(path.to_string(), mangled);
        self.aggregate_args.insert(arg.to_string());
        self.known_args.insert(arg.to_string());
        Some(())
    }

    /// Bind an element of an array reached through a field path, `o.a[k]`.
    ///
    /// The key is the whole path -- the local, the field chain, the index -- so `o.a[0]` and
    /// `o.b[0]` are different words and cannot be confused. The mangled name embeds the chain,
    /// which is what keeps the two apart. An index past the array's declared length is refused
    /// rather than bound: the element does not exist, and a fresh variable there would make a
    /// meaningless precondition look real.
    pub fn bind_path_elem(&mut self, path: &str, index: u64) -> Option<Var> {
        let PathElem { arg, local, chain, elem_w, elem_signed, len } =
            self.path_elem_types.get(path)?.clone();
        if !(1..=64).contains(&elem_w) || index >= len {
            return None;
        }
        // The mangled name is built from the *chain*, not the dotted path: a `.` in a
        // generated name would be read by the parser as a field access, and the rewrite
        // hands the name to the parser verbatim. The chain keeps `x.a[0]` and `x.b[0]`
        // distinct even though both end in `.a`/`.b` of the same local.
        let mangled = format!(
            "{arg}__pe{}_e{index}",
            chain.iter().map(|i| i.to_string()).collect::<Vec<_>>().join("_")
        );
        if let Some(v) = self.vars.get(&mangled) {
            return Some(*v);
        }
        if !self.name_is_free(&mangled) {
            return None;
        }
        let slot = self.base + self.next_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        self.next_slot += 1;
        let v = smt::var_named(slot, elem_w);
        self.vars.insert(mangled.clone(), v);
        if elem_signed {
            self.signed.insert(mangled.clone());
        }
        self.paths.insert(format!("{path}[{index}]"), mangled);
        self.path_elem_seeds.push((local, chain, index, v, elem_signed));
        Some(v)
    }

    /// Bind every nested field path a contract may name on an argument.
    ///
    /// `arg` is the source name, `ty` the argument's type (already read through a
    /// reference), and `structs` the declared layouts. The walk is depth-first over
    /// the fields whose type is itself a struct or tuple with a readable layout, so
    /// `o.i.v` is bound when `o.i` is a struct and `v` is a scalar leaf. A segment
    /// whose type has no layout -- a scalar, a reference, an unknown name -- ends
    /// that branch: the path is not bound, so a contract naming it is *refused*
    /// rather than bound to a fabricated word.
    ///
    /// Only paths of depth >= 2 are bound here: a single field is already bound by
    /// [`bind`](Self::bind), and binding it again under a second name would give one
    /// source field two variables.
    ///
    /// Depth is bounded by the type, not by a constant: a *recursive* type would
    /// make the walk unbounded, so the chain of type names on the current branch is
    /// kept and a type already on it stops the descent. The guard is the branch, not
    /// a global set, so two fields of the same type are both walked.
    pub fn bind_nested_paths(
        &mut self,
        local: u32,
        arg: &str,
        ty: &Ty,
        structs: &BTreeMap<String, StructDef>,
    ) {
        let mut w = NestedWalk { local, arg, structs, on_path: Vec::new() };
        self.walk_nested(&mut w, arg, &[], ty);
    }

    fn walk_nested(&mut self, w: &mut NestedWalk<'_>, prefix: &str, chain: &[u32], ty: &Ty) {
        // The fields of this aggregate, in field order, which *is* the MIR index.
        let fields: Vec<(String, Ty)> = match ty {
            Ty::Other(name) => match struct_lookup(w.structs, name) {
                Some(def) => def.fields.clone(),
                None => return,
            },
            Ty::Tuple(ts) => {
                ts.iter().enumerate().map(|(i, t)| (i.to_string(), t.clone())).collect()
            }
            _ => return,
        };
        if let Ty::Other(name) = ty {
            if w.on_path.iter().any(|n| n == name) {
                return;
            }
            w.on_path.push(name.clone());
        }
        for (index, (fname, fty)) in fields.iter().enumerate() {
            let mut child = chain.to_vec();
            child.push(index as u32);
            let path = format!("{prefix}.{fname}");
            // A leaf with a bit width is the value a contract can compare. An
            // aggregate is *not* bound (it has no single word) but is descended
            // into, so its scalar fields are reachable as deeper paths.
            if child.len() >= 2 && fty.width().is_some() {
                self.bind_nested(w.local, w.arg, &path, &child, fty);
            }
            // An array at any depth is subscriptable: `o.i.a[0]`. The first-level
            // pass only reaches `x.a`, so a nested array is recorded here with the
            // full chain the executor keys its element store by.
            if let Ty::Array(elem, n) = fty {
                if let Some(ew) = elem.width() {
                    self.path_elem_types.insert(
                        path.clone(),
                        PathElem {
                            arg: w.arg.to_string(),
                            local: w.local,
                            chain: child.clone(),
                            elem_w: ew,
                            elem_signed: elem.is_signed(),
                            len: *n,
                        },
                    );
                }
            }
            if matches!(fty, Ty::Other(_) | Ty::Tuple(_)) {
                self.walk_nested(w, &path, &child, fty);
            }
        }
        if matches!(ty, Ty::Other(_)) {
            w.on_path.pop();
        }
    }

    /// Bind an enum-typed argument: its tag, and each variant's payloads.
    ///
    /// The tag is the only thing a contract can compare against a variant, so it
    /// is always bound when the enum's layout is known. The payloads are bound
    /// too, so `m.Data` in a contract names the same input the body's downcast
    /// reads. A payload whose type has no bit width (a nested enum, a reference)
    /// is skipped, and a contract naming it is then refused rather than bound to
    /// a fabricated word.
    ///
    /// The tag's width is the *discriminants'*, not the dump's `isize`: the
    /// `switchInt` compares it against the variant constants, so the width only
    /// has to hold them. Using the discriminants' width keeps the tag and the
    /// payload in a width that `discriminant` reads back consistently.
    pub fn bind_enum(
        &mut self,
        local: u32,
        arg: &str,
        enum_name: &str,
        def: &EnumDef,
    ) -> Option<()> {
        if def.variants.is_empty() {
            return None;
        }
        // The tag needs enough bits for the *largest discriminant*, which an
        // explicit value can push past the variant count: `A, B = 3, C` needs
        // three bits for `4`, not the two a count of three would give.
        let width = def.tag_width();
        let tag_slot = self.base + self.next_slot;
        if tag_slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        let tag_name = format!("{arg}__tag");
        if !self.name_is_free(&tag_name) {
            return None;
        }
        self.next_slot += 1;
        let tag = smt::var_named(tag_slot, width);
        self.vars.insert(tag_name, tag);
        // The argument's own name is the tag, so `m == Mode::Idle` reads the tag
        // without a projection. Bound after the tag variable exists so the two are
        // the same word.
        self.vars.insert(arg.to_string(), tag);
        // The seeds carry the width and the *discriminant list*, because the
        // executor has to assume exactly the tag's domain -- a disjunction of the
        // real discriminants, not a `0..count` bound.
        let discs: Vec<u64> = def.variants.iter().map(|(_, _, d)| *d).collect();
        self.tag_seeds.push((local, tag, width, discs));
        self.enum_args.insert(arg.to_string());
        for (vname, payload, d) in def.variants.iter() {
            // The variant name is a constant of the tag's width, holding the
            // *discriminant* rustc assigned -- the same number a `match` arm
            // compares against. Numbering by position here is what put a contract
            // and an arm in disagreement.
            self.variant_consts.insert(format!("{enum_name}::{vname}"), (*d, width));
            self.variant_consts.insert(format!("{arg}::{vname}"), (*d, width));
            // A payload: `m.Data` is field 0 of variant `Data`. Only the first
            // payload is bound, because the MIR downcast this frontend models
            // reads `.0`; a second field would need a tuple projection the
            // executor does not carry for payloads.
            let Some(first) = payload.first() else { continue };
            let Some(w) = first.width() else { continue };
            let slot = self.base + self.next_slot;
            if slot as usize >= crate::smt::MAX_VARS {
                continue;
            }
            let mangled = format!("{arg}__v{d}_0");
            if !self.name_is_free(&mangled) {
                continue;
            }
            self.next_slot += 1;
            let v = smt::var_named(slot, w);
            self.vars.insert(mangled.clone(), v);
            // Keyed by the *discriminant*, because that is what a `Downcast`
            // projection carries: the executor stores and reads payloads under the
            // same number, and a positional key would not match a variant after an
            // explicit discriminant.
            self.payload_seeds.push((local, *d, v, w, first.is_signed()));
            if first.is_signed() {
                self.signed.insert(mangled.clone());
            }
            self.payload_paths.insert(format!("{arg}.{vname}"), mangled);
        }
        Some(())
    }
}

impl FieldEnv {
    /// Bind `ret.N` to a variable, for a postcondition that names a component of
    /// a tuple return.
    ///
    /// Unlike an argument field, the variable here is not fresh: it is whatever
    /// the executor holds for element `N` of the return place, so the contract's
    /// `ret.0` and the body's `_0.0` are the same value. `slot` is only used by
    /// the up-front parse probe, which needs *some* variable of the right width
    /// and does not care which.
    pub fn bind_ret(&mut self, index: u32, ty: &Ty, v: Var) -> Option<()> {
        // The component's own type decides. A `&T` component is *not* read
        // through to its referent here, because the executor seeds a scalar `&T`
        // argument as `Unknown` (`Ty::width` is `None` for `Ref`), so a `ret.1`
        // of type `&u8` has no value to bind. Reading through would make the probe
        // accept a component the run then cannot resolve -- the probe exists to
        // refuse exactly what the run would refuse, so it must refuse here too.
        ty.width()?;
        let mangled = format!("ret__f{index}");
        self.vars.insert(mangled.clone(), v);
        if ty.is_signed() {
            self.signed.insert(mangled.clone());
        }
        self.paths.insert(format!("ret.{index}"), mangled);
        Some(())
    }

    /// Record an enum return's tag and discriminants, so a contract can write
    /// `ret.is_ok()` / `ret.is_some()` / `ret.is_err()` / `ret.is_none()`.
    ///
    /// `is_ok`/`is_some` test the *success* variant (`Ok` is 0, `Some` is 1) and
    /// `is_err`/`is_none` the *failure* one. The tag is a value on every path (the
    /// executor passes it as the return word), so the four are total; a contract
    /// that writes them on a non-enum return is refused, because the tag they would
    /// test does not exist.
    ///
    /// A bare *payload* read (`ret.Ok <= n`) is bound separately, by
    /// [`bind_ret_payload`](Self::bind_ret_payload): it is meaningful only on the
    /// paths whose tag is that variant, so the clause it appears in is guarded on
    /// the discriminant rather than read on the wrong path.
    pub fn bind_ret_enum(&mut self, tag: Var, success: u64, failure: u64) {
        self.ret_enum_tags = Some((tag, success, failure));
    }

    /// Bind a *payload* of an enum return to a variable, so a contract can write
    /// `ret.Ok <= n` / `ret.Some <= n`.
    ///
    /// A payload is meaningful only on the paths whose tag is that variant, so the
    /// binding records the guard (`tag == discriminant`) beside the variable: the
    /// postcondition is then required only where the payload exists, and a path
    /// that returns the *other* variant makes the clause vacuous rather than
    /// checking the payload against a value it does not have. Binding the payload
    /// with no guard would compare it on every path -- a wrong value, not a weaker
    /// proof.
    ///
    /// The variable is the executor's, not a fresh one, so the contract's
    /// `ret.Ok` and the body's `((_0 as Ok).0)` name one value.
    pub fn bind_ret_payload(&mut self, vname: &str, var: Var, tag: Var, disc: u64, signed: bool) {
        let mangled = format!("ret__v_{vname}");
        // The generated name must not shadow a source name. `eval_ensures` merges
        // the field bindings *after* the arguments, so an argument literally named
        // `ret__v_Ok` would be replaced by the payload binding -- and
        // `ensures: ret.Ok == ret__v_Ok` then compares the payload with itself and
        // is *verified* for every argument value. Every other generated binding is
        // checked against `declared`; this one was inserted unconditionally, so it
        // is checked here too. On a collision the binding is dropped, and the
        // parser refuses `ret.Ok` as a name the return type does not have -- a
        // refusal, never a proof against the wrong value.
        if !self.name_is_free(&mangled) {
            return;
        }
        self.vars.insert(mangled.clone(), var);
        // `ret.Ok` and its alias `result.Ok` name the same value, so both rewrite
        // targets are recorded; the parser accepts either spelling of the return.
        self.paths.insert(format!("ret.{vname}"), mangled.clone());
        self.paths.insert(format!("result.{vname}"), mangled.clone());
        if signed {
            self.signed.insert(mangled.clone());
        }
        self.ret_payload_guards.insert(mangled, (tag, disc));
    }

    /// Bind the return payloads a contract *names*, for the parse probe.
    ///
    /// Only the named variants are bound, so a contract that never mentions a
    /// payload does not pay for one, and a payload whose type has no bit-vector
    /// width (`Ok(&u8)`) is refused only when a contract actually asks for it. The
    /// variable is throwaway (the probe discards its result); it only has to be the
    /// right width for the comparison to be well-formed.
    pub fn probe_ret_payloads(
        &mut self,
        ret_ty: &Ty,
        enums: &BTreeMap<String, EnumDef>,
        tag: Var,
        ensures: &[String],
    ) {
        let Some(def) = ret_enum_def(ret_ty, enums) else { return };
        for (vname, payload, disc) in &def.variants {
            let Some(first) = payload.first() else { continue };
            let Some(w) = first.width() else { continue };
            let named = ensures.iter().any(|e| names_ret_variant(e, vname));
            if !named {
                continue;
            }
            let slot = self.base + self.next_slot + self.next_ret_slot;
            if slot as usize >= crate::smt::MAX_VARS {
                continue;
            }
            self.next_ret_slot += 1;
            let v = smt::var_named(slot, w);
            self.bind_ret_payload(vname, v, tag, *disc, first.is_signed());
        }
    }

    /// A fresh variable for an enum return's *tag*, for the parse probe only.
    ///
    /// Allocated above every slot the run will use -- the locals (`0..base`) and
    /// the argument field/tag slots (`base..base+next_slot`) -- so the probe's
    /// throwaway tag can never collide with a variable the run declares. A
    /// collision at a *different width* is what `var_named` refuses, and it would
    /// poison the whole arena and turn every obligation `Unknown`; a slot past the
    /// run's own allocation is what makes the probe free rather than harmful.
    pub fn probe_ret_enum_slot(&mut self, width: u8) -> Option<Var> {
        let slot = self.base + self.next_slot + self.next_ret_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        self.next_ret_slot += 1;
        Some(smt::var_named(slot, width.clamp(1, 64)))
    }

    /// A fresh variable for the `index`-th return projection, for the parse probe.
    ///
    /// Only called for a component a contract actually *names* (see
    /// [`named_ret_components`](crate::mir::spec::named_ret_components)). Binding every declared component instead made a
    /// `(u8, &u8)` return unprobeable -- component 1 is a reference with no
    /// bit-vector width -- so the whole function was skipped for a component no
    /// contract asked about, even when the contract only mentioned `ret.0`.
    pub fn probe_ret_slot(&mut self, index: u32, ty: &Ty) -> Option<Var> {
        let w = ty.width()?;
        // Past the field slots, so a return component and an argument field never
        // share an index.
        let slot = self.base + self.next_slot + self.next_ret_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        self.next_ret_slot += 1;
        let v = smt::var_named(slot, w);
        self.bind_ret(index, ty, v)?;
        Some(v)
    }

    /// Bind a slice argument's length to a fresh symbolic variable.
    ///
    /// `xs.len()` has no constant value — the length is whatever the caller
    /// passed — so it is an input, exactly like the elements. The same variable
    /// is handed to the executor as a `len_seed`, which is what makes the
    /// contract's `xs.len()` and the body's `PtrMetadata(_1)` one value.
    pub fn bind_indexed_len(
        &mut self,
        local: u32,
        arg: &str,
        elem_w: u8,
        elem_signed: bool,
    ) -> Option<Var> {
        // `elem_w == 0` is the unmodelled-width sentinel (a generic `&[T]`): the
        // length is still a value, so it is bound, but no element can be, which is
        // what keeps `v.len()` answerable while `v[0]` stays refused.
        if elem_w != 0 && !(1..=64).contains(&elem_w) {
            return None;
        }
        let len_name = format!("{arg}__len");
        if !self.name_is_free(&len_name) {
            return None;
        }
        let slot = self.base + self.next_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        self.next_slot += 1;
        let v = smt::var_named(slot, USIZE_WIDTH);
        self.vars.insert(len_name, v);
        self.paths.insert(format!("{arg}.len()"), format!("{arg}__len"));
        self.indexed.insert(arg.to_string(), (local, elem_w, None, elem_signed));
        self.len_seeds.push((local, v, elem_w, elem_signed));
        self.known_args.insert(arg.to_string());
        Some(v)
    }

    /// Bind an *enum-typed field* of a struct argument: the field's name is the
    /// tag, and the tag is a symbolic input whose domain is the variant
    /// discriminants.
    ///
    /// The value of a unit-only enum *is* its tag, so the field also goes through
    /// [`bind_bits`](Self::bind_bits) at the tag's width: a contract's `c.op` and
    /// the body's `((*_1).0)` then read one variable. Only the tag is modelled --
    /// a variant *payload* reached through a field projection is still refused,
    /// which is the honest boundary (`get`'s downcast arm answers a payload of a
    /// local, not of a field).
    pub fn bind_enum_field(
        &mut self,
        local: u32,
        arg: &str,
        field: &str,
        index: u32,
        def: &EnumDef,
    ) -> Option<()> {
        if def.variants.is_empty() {
            return None;
        }
        let width = def.tag_width();
        self.bind_bits(local, arg, field, index, width, false)?;
        let tag = *self.vars.get(&format!("{arg}__f{index}"))?;
        let discs: Vec<u64> = def.variants.iter().map(|(_, _, d)| *d).collect();
        self.field_tag_seeds.push((local, index, tag, width, discs));
        Some(())
    }

    /// Bind the *length* of a slice- or `str`-typed field: `self.slice.len()`.
    ///
    /// The value is a fresh `usize` input. A field's length is not in the dump and
    /// not in the type, so there is nothing to read it from -- and reading nothing
    /// is what made `if self.index < self.slice.len()` unknown, so every such
    /// `match`/`if` in `serde_json`'s readers reported "unmodelled switch
    /// discriminant". See [`path_len_seeds`](Self::path_len_seeds) for why only a
    /// slice/`str` field is bound and a `Vec` field is not.
    pub fn bind_field_len(&mut self, local: u32, arg: &str, field: &str, index: u32) -> Option<()> {
        let slot = self.base + self.next_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        let mangled = format!("{arg}__f{index}__len");
        if !self.name_is_free(&mangled) {
            return None;
        }
        self.next_slot += 1;
        let v = smt::var_named(slot, USIZE_WIDTH);
        self.vars.insert(mangled.clone(), v);
        self.path_len_seeds.push((local, vec![index], v));
        self.paths.insert(format!("{arg}.{field}.len()"), mangled);
        Some(())
    }

    /// Whether a field's type is a slice-like value whose length is an input.
    fn field_has_len(ty: &Ty) -> bool {
        matches!(ty, Ty::Ref(inner) if matches!(**inner, Ty::Slice(_)) || **inner == Ty::Other("str".into()))
    }

    /// Bind an array argument's length to its *constant*, `N`.
    ///
    /// Unlike a slice, an array's length is part of its type, so `a.len()` is the
    /// constant `N` and not an input: there is nothing for the caller to choose.
    /// Binding it to a fresh variable would be the unsound direction — it would
    /// admit lengths the type excludes, so a contract proved at length 4 would
    /// claim to hold at any length.
    pub fn bind_array_len(
        &mut self,
        local: u32,
        arg: &str,
        elem_w: u8,
        elem_signed: bool,
        n: u64,
    ) -> Option<()> {
        if !(1..=64).contains(&elem_w) {
            return None;
        }
        let len_name = format!("{arg}__len");
        if !self.name_is_free(&len_name) {
            return None;
        }
        let v = smt::word(n, USIZE_WIDTH);
        self.vars.insert(len_name, v);
        self.paths.insert(format!("{arg}.len()"), format!("{arg}__len"));
        self.indexed.insert(arg.to_string(), (local, elem_w, Some(n), elem_signed));
        self.len_seeds.push((local, v, elem_w, elem_signed));
        self.array_lens.push((local, n));
        self.known_args.insert(arg.to_string());
        Some(())
    }

    /// Bind one element of a slice or array argument to a fresh symbolic variable.
    ///
    /// `xs[k]` is a distinct input per index — two indices are two variables, so
    /// `xs[0] == xs[1]` is not provable — and the same index twice is the same
    /// variable. The element width is the *referent* width (`u8` for `[u8; 4]`),
    /// not the length's.
    ///
    /// An array index past its length is refused rather than bound: the element
    /// does not exist, so a contract naming it is about nothing, and a fresh
    /// variable there would make a meaningless precondition look like a real one.
    fn bind_indexed_elem(&mut self, arg: &str, index: u64) -> Option<Var> {
        let (local, elem_w, fixed_len, elem_signed) = *self.indexed.get(arg)?;
        if !(1..=64).contains(&elem_w) {
            return None;
        }
        if let Some(n) = fixed_len {
            if index >= n {
                return None;
            }
        }
        // Already bound (the same index twice in one contract): reuse it, so
        // `xs[0] <= xs[0]` is `x <= x` rather than two unrelated inputs.
        let mangled = format!("{arg}__e{index}");
        if let Some(v) = self.vars.get(&mangled) {
            return Some(*v);
        }
        if !self.name_is_free(&mangled) {
            return None;
        }
        let slot = self.base + self.next_slot;
        if slot as usize >= crate::smt::MAX_VARS {
            return None;
        }
        self.next_slot += 1;
        let v = smt::var_named(slot, elem_w);
        self.vars.insert(mangled.clone(), v);
        // The element's signedness has to reach the *parser* too, not only the
        // executor's seeds. Every other binding site records it here, and this one
        // did not, so `is_signed_name("xs__e0")` was false for an `i8` element and
        // a contract read `xs[0] < 0` as unsigned -- never true -- which is the
        // exact confusion `signed_slice_element_is_signed` exists to catch. The
        // false reading also refused `xs[0] == i8::MIN` as a signed/unsigned mix
        // once that check was added, so the missing insert showed up twice.
        if elem_signed {
            self.signed.insert(mangled.clone());
        }
        self.paths.insert(format!("{arg}[{index}]"), mangled);
        self.elem_seeds.push((local, index, v, elem_signed));
        Some(v)
    }

    /// Bind a symbolic index: the index variable, and every element of the array
    /// or slice, so the parser can build the ite chain from bindings that already
    /// exist.
    ///
    /// The index is a fresh input (whatever the caller passed) and the elements
    /// are the same ones a literal `a[k]` would bind, so `a[i]` and `a[0]` share
    /// their element variables and the two cannot disagree. The *range* is not
    /// checked here: the bound is recorded in `sym_bound`, and the contract is
    /// refused unless the precondition establishes it.
    ///
    /// The range enumerated is [`IndexBound::Const`] for an array (its type
    /// length) and [`IndexBound::Len`] for a slice (its length variable, which is
    /// symbolic), so a slice's chain enumerates `0..MAX_INDEX_CHAIN` and is exact
    /// only where the length is within that.
    ///
    /// Every element is bound up front rather than on first use because the
    /// postcondition is evaluated in a closure that cannot hold a `&mut`, and
    /// because the executor is handed the same element variables as seeds: an
    /// element the contract did not bind would be created fresh by the body and
    /// the two `a[i]` would then be different values that look alike.
    pub fn bind_sym_index(
        &mut self,
        arg: &str,
        elem_w: u8,
        bound: IndexBound,
        index_name: &str,
        index: Var,
    ) -> Option<Var> {
        if !(1..=64).contains(&elem_w) {
            return None;
        }
        // A slice has no length in its type, so the chain enumerates
        // `0..MAX_INDEX_CHAIN` and is exact only where the length is within that.
        // The obligation is recorded in `sym_bound` and established by the caller.
        let steps = match bound {
            IndexBound::Const(n) if n <= MAX_INDEX_CHAIN => n,
            IndexBound::Const(_) => return None,
            IndexBound::Len(_) => MAX_INDEX_CHAIN,
        };
        if let Some(v) = self.sym_index.get(arg) {
            // The same array subscripted by two different indices has no single
            // chain to rewrite to. Refusing keeps the second subscript a refusal
            // rather than silently reusing the first chain.
            //
            // The comparison is on the *bound index variable*, not on the name, so
            // two spellings of one index (`a[i]` and `a[k]` where `let k = i`)
            // share a chain rather than colliding. That is what makes an alias a
            // rename and nothing more.
            if *v != index {
                return None;
            }
            // The same index under a new spelling: it names the same element, so
            // record the spelling and let the rewrite replace it too. Returning
            // early here left the second spelling unrewritten, and the parser then
            // refused the whole contract as an unknown name.
            self.sym_index_names.entry(arg.to_string()).or_default().insert(index_name.to_string());
            return Some(*v);
        }
        // The elements first, so the chain has all of them to build from.
        let mut elems = Vec::with_capacity(steps as usize);
        for k in 0..steps {
            elems.push(self.bind_indexed_elem(arg, k)?);
        }
        let v = index;
        self.sym_index.insert(arg.to_string(), v);
        self.sym_index_names.entry(arg.to_string()).or_default().insert(index_name.to_string());
        // `ite(i == 0, e0, ite(i == 1, e1, ... ite(i == N-1, e_{N-1}, 0)))`.
        // The fall-through is unreachable: every use of the chain is guarded by
        // `i < N` (conjoined by `eval_*`, or assumed from the body's own bounds
        // assert), so the value chosen for `i >= N` is never observed.
        let mut chain = smt::word(0, elem_w);
        for k in (0..steps).rev() {
            chain = smt::ite(smt::eq_const(v, k), elems[k as usize], chain);
        }
        self.sym_chain.insert(arg.to_string(), chain);
        // The rewrite replaces `a[i]` with this name, and the parser resolves it
        // from `vars`, so the chain has to be reachable by name.
        let chain_name = format!("{arg}__chain");
        if !self.name_is_free(&chain_name) {
            return None;
        }
        self.vars.insert(chain_name.clone(), chain);
        // The chain stands for an element of `arg`, so the parser must know the
        // element's signedness for the same reason `bind_indexed_elem` does: a
        // `a[i]` over `[i8; N]` read as unsigned makes `a[i] < 0` never true.
        if self.indexed.get(arg).is_some_and(|&(_, _, _, es)| es) {
            self.signed.insert(chain_name.clone());
        }
        self.paths.insert(chain_name.clone(), chain_name);
        self.sym_bound.insert(arg.to_string(), bound);
        Some(v)
    }

    /// `(index variable, bound)` for every indexed argument a contract
    /// subscripts symbolically, so the caller can require that the precondition
    /// establishes each index is in range.
    ///
    /// The ite chain has a fall-through for an out-of-range index (it has to
    /// return *something*), so the chain is only an honest model where the index
    /// is in range. Rather than refuse the subscript, the caller proves the
    /// precondition implies the bound; if it does not, the contract is refused.
    /// Conjoining the bound into the precondition instead would be unsound,
    /// because it would quietly strengthen what the source asked to be checked.
    ///
    /// The bound is an [`IndexBound`] rather than a `u64` because a slice's is a
    /// *term*: its length is a symbolic input. An array's is still the constant
    /// from its type, wrapped so the two travel as one shape.
    pub fn index_guards(&self) -> Vec<(Var, IndexBound)> {
        self.sym_index
            .iter()
            .filter_map(|(arg, v)| {
                let bound = *self.sym_bound.get(arg)?;
                Some((*v, bound))
            })
            .collect()
    }

    /// `(local, steps)` for every *slice* the contract subscripts symbolically,
    /// so the executor can build its own chain over the same range.
    ///
    /// Only slices appear here. An array's chain comes from its type length, which
    /// the executor already has from `array_lens`; a slice's has no type length,
    /// so the executor can only build one when the contract established
    /// `len <= MAX_INDEX_CHAIN`, which is exactly what `sym_bound` records. A
    /// slice whose bound the contract did *not* establish is absent, and its
    /// symbolic subscript stays refused rather than becoming a chain that
    /// enumerates a range the length may exceed.
    pub fn slice_chain_steps(&self) -> Vec<(u32, u64)> {
        self.sym_bound
            .iter()
            .filter_map(|(arg, bound)| {
                let (local, _, _, _) = self.indexed.get(arg)?;
                match bound {
                    IndexBound::Len(_) => Some((*local, MAX_INDEX_CHAIN)),
                    IndexBound::Const(_) => None,
                }
            })
            .collect()
    }

    /// Bind every indexed element a contract text names, so the rewrite has a
    /// binding for each and the run needs no mutable access to the environment.
    ///
    /// Scanning the text up front rather than binding on demand keeps
    /// `eval_requires` / `eval_ensures` taking `&FieldEnv`: the postcondition is
    /// evaluated inside an `Fn` closure the executor calls on every returning
    /// path, and that closure cannot hold a `&mut`. It also means an element the
    /// body reads but the contract does not is bound by the *executor* (through
    /// `index_elem`), and the two agree because both key on the same index.
    pub fn bind_index_refs(&mut self, text: &str, args: &BTreeMap<String, Var>) {
        let chars: Vec<char> = text.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            if chars[i].is_alphabetic() || chars[i] == '_' {
                let start = i;
                while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                    i += 1;
                }
                let ident: String = chars[start..i].iter().collect();
                // An array reached through a field path, `x.a[0]`. The scanner reads `x` first,
                // so the dotted run has to be recognised from the *start* of the identifier, not
                // from a later segment. A run that has an element type recorded and is followed by
                // `[digits]` binds an element of that array; the whole-argument branch below only
                // sees the bare `a[0]` spelling, so the two do not overlap.
                if chars.get(i) == Some(&'.') {
                    if let Some((end, path)) = longest_dotted_run(&chars, start) {
                        if self.path_elem_types.contains_key(&path) && chars.get(end) == Some(&'[')
                        {
                            let mut j = end + 1;
                            let digits: String =
                                chars[j..].iter().take_while(|c| c.is_ascii_digit()).collect();
                            j += digits.len();
                            if !digits.is_empty() && chars.get(j) == Some(&']') {
                                if let Ok(k) = digits.parse::<u64>() {
                                    self.bind_path_elem(&path, k);
                                }
                                i = j + 1;
                                continue;
                            }
                        }
                    }
                }
                if chars.get(i) == Some(&'[') {
                    let mut j = i + 1;
                    let digits: String =
                        chars[j..].iter().take_while(|c| c.is_ascii_digit()).collect();
                    j += digits.len();
                    if !digits.is_empty() && chars.get(j) == Some(&']') {
                        if let Ok(k) = digits.parse::<u64>() {
                            self.bind_indexed_elem(&ident, k);
                        }
                        i = j + 1;
                        continue;
                    }
                    // Not a literal index: a symbolic subscript of an *array*,
                    // `a[i]`. Only an array has a finite domain to enumerate; a
                    // slice's length is a symbolic input, so `xs[i]` is left
                    // unbound and the parser refuses it. Binding here (rather
                    // than in the parser) keeps the element variables in
                    // `elem_seeds`, so the executor is handed the same ones.
                    // Anything that is not a name the contract may use is left
                    // unbound and refused by the parser -- a refusal, not a
                    // wrong value.
                    let close = chars[j..].iter().position(|c| *c == ']').map(|p| p + j);
                    if let Some(close) = close {
                        let inner: String = chars[i + 1..close].iter().collect();
                        // The index has to be a name the contract may use -- an
                        // argument, or a local that is a direct alias of one
                        // (`let k = i; a[k]`). A compound index (`a[i + 1]`) is
                        // left unbound and refused by the parser rather than
                        // mis-modelled.
                        if let Some(&index) = args.get(&inner) {
                            // The bound is the array's type length or, for a
                            // slice, the length *variable* -- which is why the
                            // argument's length has to be bound before this runs.
                            // A slice whose length the contract never named has
                            // no variable to bound the chain by, so it is left
                            // unbound and refused.
                            if let Some((_, elem_w, fixed_len, _)) =
                                self.indexed.get(&ident).copied()
                            {
                                let bound = match fixed_len {
                                    Some(n) => Some(IndexBound::Const(n)),
                                    None => self
                                        .vars
                                        .get(&format!("{ident}__len"))
                                        .map(|l| IndexBound::Len(*l)),
                                };
                                if let Some(bound) = bound {
                                    self.bind_sym_index(&ident, elem_w, bound, &inner, index);
                                }
                            }
                        }
                        i = close + 1;
                        continue;
                    }
                }
                continue;
            }
            i += 1;
        }
    }
}

/// The type parameters a `struct` head declares: `struct C<Op, T>` -> `["Op", "T"]`.
///
/// Only names are kept, and only a balanced `<...>` immediately after the struct's
/// own name counts, so a lifetime or a bound (`T: Ord`) does not leak into the list.
/// Whether a field's enum tag may be seeded from the *source* declaration.
///
/// Off: see the comment at the seed site. A tag seeded from source is an assumption
/// about the concrete type, and the source cannot be trusted to name it -- three
/// review rounds each found a shape where it named the wrong enum, and a wrong tag
/// domain excludes real variants, which is a false proof.
const FIELD_ENUM_SEEDS: bool = false;

/// Whether a contract clause names `ret.<vname>` (or `result.<vname>`).
///
/// The same textual scan `named_ret_components` uses for `ret.N`, but matching a
/// variant *name* rather than a component index. It decides which payloads the
/// probe binds; a name that is not a variant is left for the parser to refuse.
fn names_ret_variant(text: &str, vname: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i].is_alphabetic() || chars[i] == '_' {
            let start = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let ident: String = chars[start..i].iter().collect();
            if (ident == "ret" || ident == "result") && chars.get(i) == Some(&'.') {
                let j = i + 1;
                let mut k = j;
                while k < chars.len() && (chars[k].is_alphanumeric() || chars[k] == '_') {
                    k += 1;
                }
                let field: String = chars[j..k].iter().collect();
                if field == vname {
                    return true;
                }
            }
            continue;
        }
        i += 1;
    }
    false
}

/// Bind the return payloads a contract names, for the *run*.
///
/// `projs` is the executor's return-payload list, keyed by discriminant; the
/// payload's own type comes from the enum's layout, so the contract's `ret.Ok`
/// and the body's `((_0 as Ok).0)` name the same variable. A variant the contract
/// names but no path produced stays unbound, so a postcondition about it is
/// refused rather than checked against a fabricated value -- the same rule
/// `ret.N` follows.
pub fn bind_ret_payloads(
    fields: &mut FieldEnv,
    ret_ty: &Ty,
    enums: &BTreeMap<String, EnumDef>,
    tag: Var,
    projs: &[(u64, Var)],
    ensures: &[String],
) {
    let Some(def) = ret_enum_def(ret_ty, enums) else { return };
    for (vname, payload, disc) in &def.variants {
        let Some(first) = payload.first() else { continue };
        if first.width().is_none() {
            continue;
        }
        if !ensures.iter().any(|e| names_ret_variant(e, vname)) {
            continue;
        }
        if let Some((_, v)) = projs.iter().find(|(k, _)| k == disc) {
            fields.bind_ret_payload(vname, *v, tag, *disc, first.is_signed());
        }
    }
}

/// Bind every field of every struct-typed argument to a symbolic variable.
///
/// A struct argument has no width of its own (`Ty::Other("Config")`), so it gets
/// no variable in [`arg_vars`](crate::mir::spec::arg_vars) and a contract that names it directly is refused.
/// Its *fields* do have widths, and those are what a contract wants to talk
/// about. Each field becomes its own symbolic input, so `c.lo` and `c.hi` are
/// independent — which is the honest model: the frontend has no way to know the
/// caller's invariant relating them, so assuming one would be unsound.
///
/// The struct's layout comes from `structs`, read from the same source as the
/// contract. A struct that is not there yields no bindings, and a contract naming
/// one of its fields is then refused by the parser as an unknown name.
pub fn field_env(
    f: &crate::mir::parse::MirFn,
    structs: &BTreeMap<String, StructDef>,
    enums: &BTreeMap<String, EnumDef>,
) -> FieldEnv {
    field_env_named(f, None, structs, enums)
}

/// [`field_env`], with the contract's own names for the arguments.
///
/// An inherited trait contract names a field `c.lo` where `c` is the
/// *declaration's* name for a parameter the implementation may call something
/// else. The field bindings are keyed by the argument name, so they have to be
/// built under the contract's name or the contract's `c.lo` resolves to nothing --
/// and a contract that resolves to nothing is refused, not guessed at.
pub fn field_env_named(
    f: &crate::mir::parse::MirFn,
    rename: Option<&ArgRename>,
    structs: &BTreeMap<String, StructDef>,
    enums: &BTreeMap<String, EnumDef>,
) -> FieldEnv {
    let contract_name = |l: crate::mir::parse::LocalIdx| -> String {
        rename.and_then(|r| r.name_of(l)).map(|s| s.to_string()).unwrap_or_else(|| f.name_of(l))
    };
    // `base` is one past the highest local the function declares. Every local is
    // seeded at its own index before any field variable is read, so starting here
    // keeps the two index spaces disjoint for any function, not just a small one.
    let mut env =
        FieldEnv { base: f.locals.keys().max().map(|m| m + 1).unwrap_or(0), ..Default::default() };
    // Every source name in scope, recorded before any binding is generated: the
    // mangled names are checked against this set, so a generated binding can
    // never shadow an argument of the same name.
    for &l in &f.arg_locals {
        env.declared.insert(contract_name(l));
    }
    for &l in &f.arg_locals {
        let Some(ty) = f.ty_of(l) else { continue };
        // A reference to a struct is read through: `&Config` and `Config` have the
        // same fields, and the executor treats `*_1` as `_1`.
        let base = match ty {
            Ty::Ref(inner) => inner.as_ref(),
            other => other,
        };
        let arg = contract_name(l);
        // A slice argument: `&[u8]`. Its length is a symbolic input, and its
        // elements are bound on demand (by `bind_index_refs` for the contract and
        // by the executor for the body).
        //
        // A *generic* `&[T]` has no element width (`elem.width()` is `None`), but
        // its length is still a value: `v.len()`/`v.is_empty()` read only the
        // length. Binding it with the `0` sentinel keeps those answerable while
        // every element operation stays refused, which is what lets an ordinary
        // generic slice helper decide instead of being dropped whole.
        if let Ty::Slice(elem) = base {
            match elem.width() {
                Some(w) => {
                    env.bind_indexed_len(l, &arg, w, elem.is_signed());
                }
                None => {
                    env.bind_indexed_len(l, &arg, 0, false);
                }
            }
            continue;
        }
        // An array argument: `[u8; 4]`. Its length is the constant in its type,
        // so unlike a slice there is nothing for the caller to choose; the
        // elements are still distinct inputs per index.
        if let Ty::Array(elem, n) = base {
            if let Some(w) = elem.width() {
                env.bind_array_len(l, &arg, w, elem.is_signed(), *n);
            }
            continue;
        }
        // A `Vec<T>` argument: like a slice, its length is a symbolic input and its
        // elements are distinct inputs per index -- the caller chose the length and
        // the contents. Binding the length is what makes `v.len()` and `v[0]` in a
        // contract readable, and what the executor's `Index` bounds check needs to
        // be discharged rather than refused. The container identity is the *full*
        // standard path (`std::vec::Vec` / `alloc::vec::Vec`), so a user type
        // spelled `Vec` falls through to the struct path and is never read as the
        // container.
        if let Ty::Other(name) = base {
            if let Some(elem) = crate::mir::exec::vec_elem_ty_loose(name) {
                match elem.width() {
                    Some(w) => {
                        env.bind_indexed_len(l, &arg, w, elem.is_signed());
                    }
                    None => {
                        env.bind_indexed_len(l, &arg, 0, false);
                    }
                }
                continue;
            }
        }
        let Ty::Other(name) = base else { continue };
        // An enum argument: its tag is a symbolic input with the enum's arity as
        // its domain, and each variant's payload is its own input. Checked before
        // the struct path because an enum name is an `Other` too, and binding it
        // as a struct with no fields would silently lose the tag.
        //
        // A *declared* layout always wins. `Option` and `Result` are the two the
        // reader knows without a declaration, because `checked_*` and the `?`
        // operator hand them to real functions and no source file declares them;
        // `std_enum_def` reconstructs their layout from the type's generic
        // arguments. `Shadow` is a declared `enum { Some, None }` and is not
        // `Option`, so it must reach `enums` first.
        if let Some(def) = enums.get(name) {
            env.bind_enum(l, &arg, name, def);
            continue;
        }
        if let Some(def) = std_enum_def(name) {
            env.bind_enum(l, &arg, name, &def);
            continue;
        }
        // A `&str` argument: its length is a symbolic input exactly as a slice's
        // is (a `str` is unsized, so the length lives in the fat pointer), and
        // `s.len()`/`s.is_empty()` read only that length. Binding it with the
        // unmodelled-width sentinel keeps those answerable while every element
        // operation stays refused. A `String` is *not* `str`: its own type is
        // `alloc::string::String`, so a `s.len()` on one goes through a deref to
        // a `&str` local the binder never saw and stays a refusal.
        //
        // Rust lets a user type shadow the primitive name (`pub struct str { .. }`,
        // which rustc prints at the crate root as the bare `str`), so the
        // declared layout is consulted *first*: a `str` with a declaration is the
        // user's type and is bound as a struct below, not as the primitive. Only
        // when nothing declares `str` is the primitive meant.
        if name == "str" && struct_lookup(structs, name).is_none() {
            env.bind_indexed_len(l, &arg, 0, false);
            continue;
        }
        // Recorded whether or not a layout was found, so a contract naming a field
        // gets a message about the field even when the struct's definition was not
        // readable.
        env.declare_arg(&arg);
        let Some(def) = struct_lookup(structs, name) else { continue };
        for (i, (fname, fty)) in def.fields.iter().enumerate() {
            // An enum-typed field is bound as its *tag*, which is the only thing a
            // `match` on it reads. Checked before `bind`, because `bind` returns
            // `None` for a type with no width and the field would stay unseeded.
            if let Ty::Other(fname_ty) = fty {
                // A field typed by the struct's own *type parameter* (`C<Op> { op:
                // Op }`) names whatever the caller instantiated. Resolving it to a
                // same-named enum would assume that enum's discriminants as the tag
                // domain -- and the concrete argument may be a different enum, whose
                // other variants the model would then rule out: a false proof. The
                // seed is refused, which leaves the match undecided.
                match &def.params {
                    // `None` is "the head was not readable": refuse rather than
                    // assume, because a wrong domain excludes real arms.
                    None => {
                        env.declare_arg(&arg);
                        continue;
                    }
                    Some(ps) if ps.iter().any(|p| p == fname_ty) => {
                        env.declare_arg(&arg);
                        continue;
                    }
                    Some(_) => {}
                }
                // **Withdrawn under A1.** Seeding a tag from the *source* field
                // type means assuming an enum's discriminants as the tag domain,
                // and every ambiguity in the source scan then becomes a false
                // proof: a type parameter shadowing an enum, a `<` inside a field
                // type, a `Fn(...)` bound read as tuple fields, an *imported* enum
                // sharing a name with a crate-root one, a comment inside the head.
                // Three review rounds found three more such holes, so the seed is
                // off until the field's type can be confirmed from the MIR dump
                // itself rather than guessed from one source line. A match on such
                // a field is then undecided -- a lost proof, never a wrong one.
                // `enum_in_scope`/`std_enum_def` stay because the *body's* own
                // `discriminant` path and the locally constructed enums use them.
                if FIELD_ENUM_SEEDS {
                    let def = enum_in_scope(enums, &def.key, fname_ty)
                        .cloned()
                        .or_else(|| std_enum_def(fname_ty));
                    if let Some(def) = def {
                        env.bind_enum_field(l, &arg, fname, i as u32, &def);
                    }
                }
            }
            env.bind(l, &arg, fname, i as u32, fty);
            if FieldEnv::field_has_len(fty) {
                env.bind_field_len(l, &arg, fname, i as u32);
            }
            // An array-typed field is subscriptable: `o.a[0]`. Recorded so a contract's
            // `o.a[0]` can bind an element variable of the right width, and the executor seeds
            // it under the same `(local, [i], index)` key the body's write lands on.
            if let Ty::Array(elem, n) = fty {
                if let Some(w) = elem.width() {
                    env.path_elem_types.insert(
                        format!("{arg}.{fname}"),
                        PathElem {
                            arg: arg.clone(),
                            local: l,
                            chain: vec![i as u32],
                            elem_w: w,
                            elem_signed: elem.is_signed(),
                            len: *n,
                        },
                    );
                }
            }
        }
        // Nested paths: `o.i.v` and, for a *named-field* struct, `o.i` too (its
        // field names are not numeric, so the single-field pass above skipped them).
        // A tuple struct's `.0` is already bound by `bind`, and `bind_nested` only
        // takes depth >= 2, so the two passes do not overlap.
        env.bind_nested_paths(l, &arg, base, structs);
    }
    env
}
