#!/usr/bin/env python3
"""Writes `src/mir/link/library.mir`: what the iterators of the standard library do, as MIR.

    python3 tools/library/bodies.py > src/mir/link/library.mir

Each `body(name, parameters, returns, locals, blocks)` is one function. A local has a name and is
`$name` in a line, and a block has one and is `@name`; both get their numbers here. `_0` is what
is returned and `_1`, `_2` are the parameters, as in all MIR. The first block that is listed is the
one that a function begins with.

The types stand for any type: `I` and `J` are iterators, `Item` and `Other` what they give, `F` is a
closure, `B` what it gives, `U` something that an iterator can be made of, and `Out` what an adapter
gives. An adapter, `std::iter::Take<I>`, is a struct whose fields are in the order in which
`src/mir/exec/walkers.rs` has them.

What is written here is what the documentation says, and not how `std` does it today. Where that
leaves something open the body must not decide it: `up_to(n)` is any number that is no more than
`n`, and other such calls are refused in `src/mir/exec/library.rs`.
"""

import re

out = []


def body(name, params, ret, locs, blocks):
    """Write a function."""
    given = ", ".join(f"_{i}: {ty}" for i, ty in enumerate(params, 1))
    out.append(f"fn {name}({given}) -> {ret} {{")
    out.append(f"    let mut _0: {ret};")
    local = {}
    for i, (what, ty) in enumerate(locs.items(), len(params) + 1):
        local[what] = f"_{i}"
        out.append(f"    let mut _{i}: {ty};")
    number = {b: f"bb{i}" for i, b in enumerate(blocks)}
    for b, lines in blocks.items():
        out.extend(["", f"    {number[b]}: {{"])
        for line in lines:
            line = re.sub(r"@(\w+)", lambda m: number[m[1]], line)
            out.append(f"        {re.sub(r'[$](\w+)', lambda m: local[m[1]], line)};")
        out.append("    }")
    out.extend(["}", ""])


# Types.


def opt(ty):
    return f"std::option::Option<{ty}>"


def vec(ty):
    return f"std::vec::Vec<{ty}>"


def vecs(a, b):
    return f"({vec(a)}, {vec(b)})"


def adapter_of(name, params):
    return f"std::iter::{name}<{params}>"


UNIT = "()"
VI = vec("Item")
STR = "std::string::String"
OUT, MOST, INNER = opt("Out"), opt("usize"), opt("Inner")
HINT = f"(usize, {MOST})"
MAPPED = "std::iter::Map<I, F>"

# The locals that go with `ask`, `call` and `inner`.
ASKS = {"r": "&mut I", "o": opt("Item"), "d": "isize"}
CALLS = {"g": "&mut F"}
HINTS = {"r": "&I", "h": HINT}

# Values.


def some(value, ty, into="_0"):
    return f"{into} = std::option::Option::<{ty}>::Some({value})"


def none(ty, into="_0"):
    return f"{into} = std::option::Option::<{ty}>::None"


def got(option, ty="Item"):
    """What is in an option."""
    return f"((${option} as Some).0: {ty})"


def field(n, ty="usize"):
    """A field of the adapter that a method is of."""
    return f"((*_1).{n}: {ty})"


ITEM = got("o")
LOWER, UPPER = "($h.0: usize)", f"($h.1: {MOST})"
LOWER2, UPPER2 = "($k.0: usize)", f"($k.1: {MOST})"


def at_most(option):
    """The number in the second part of a hint."""
    return f"copy (({option} as Some).0: usize)"


# Lines.


def to(block):
    """Where a call goes on."""
    return f"-> [return: @{block}, unwind continue]"


def dead(*names):
    return [f"StorageDead(${name})" for name in names]


def again(*names, to="head"):
    return dead(*names) + [f"goto -> @{to}"]


def call(f, args, tys, then, into="$v"):
    """Call a closure."""
    comma = "," if len(args) == 1 else ""
    return [
        f"$g = &mut {f}",
        f"$a = ({', '.join(args)}{comma})",
        f"{into} = <F as FnMut<({', '.join(tys)}{comma})>>::call_mut(move $g, move $a) {to(then)}",
    ]


def fits(a, b, then, sign="+"):
    """Go on where `$s`, what an operation gave with a flag beside it, did not overflow."""
    says = f'"attempt to compute `{{}} {sign} {{}}`, which would overflow", copy {a}, {b}'
    return f"assert(!move ($s.1: bool), {says}) -> [success: @{then}, unwind continue]"


def push(into, item, then, ty="Item"):
    return [f"$w = &mut {into}", f"$u = Vec::<{ty}>::push(move $w, {item}) {to(then)}"]


def inner(place, then, ty="I", ref="r", hint="h"):
    """Ask what is inside how many it has."""
    return [
        f"${ref} = &{place}",
        f"${hint} = <{ty} as Iterator>::size_hint(move ${ref}) {to(then)}",
    ]


NOTHING = [some("const 0_usize", "usize", "$u"), "_0 = (const 0_usize, move $u)", "return"]


def nothing_in(hint, then):
    return [NOTHING[0], f"${hint} = (const 0_usize, move $u)", f"goto -> @{then}"]


SAT = "core::num::<impl usize>::saturating_%s(%s, %s) "
OVER = "core::num::<impl usize>::checked_add(%s, %s) "
MIN = "std::cmp::min::<usize>(%s, %s) "

# Blocks.

NEXT, BACK = "<%s as Iterator>::next", "<%s as DoubleEndedIterator>::next_back"
DIRS = ("next", NEXT, BACK), ("next_back", BACK, NEXT)
GIVE = {"none": [none("Out"), "return"], "end": ["return"]}


def ask(step, place, yes, no, head, o="o", r="r", d="d", I="I"):
    """Ask for the next item, and look whether there is one."""
    seen = head + "_got"
    return {
        head: [f"${r} = &mut {place}", f"${o} = {step % I}(move ${r}) {to(seen)}"],
        seen: [
            f"StorageDead(${r})",
            f"${d} = discriminant(${o})",
            f"switchInt(move ${d}) -> [1: @{yes}, otherwise: @{no}]",
        ],
    }


def ends(*places):
    """Let go of these, and return."""
    names = ["end"] + [f"end{i}" for i in range(1, len(places) + 1)]
    blocks = {b: [f"drop({p}) {to(n)}"] for b, p, n in zip(names, places, names[1:])}
    return {**blocks, names[-1]: ["return"]}


def clear(place, ty, then, name):
    """Let go of what is in an option, and leave none there."""
    done = name + "ed"
    return {name: [f"drop({place}) {to(done)}"], done: [none(ty, place), f"goto -> @{then}"]}


# Functions.


def adapter(name, params, method, ret, locs, blocks, more=()):
    """A method of an adapter."""
    body(f"{name}::{method}", [f"&mut {adapter_of(name, params)}", *more], ret, locs, blocks)


def make(method, params, name, of, values, locs={}, before={}):
    """A method that makes an adapter."""
    made = [f"_0 = std::iter::{name}::<{of}>({', '.join(values)})", "return"]
    body(method, params, adapter_of(name, of), locs, {**before, "make": made})


def hint(name, params, locs, blocks):
    """The `size_hint` of an adapter: how many there are at least and at most."""
    body(f"{name}::size_hint", [f"&{adapter_of(name, params)}"], HINT, locs, blocks)


def trying(kind, good):
    """What `?` is about: the type, the number and the name of the variant that it goes on with,
    how to stop at the other one, and how to make the first."""
    if kind == "option":
        make, number, name = f"std::option::Option::<{good}>", "1", "Some"
        stop = lambda _: [f"_0 = {make}::None"]
    elif kind == "result":
        make, number, name = f"std::result::Result::<{good}, E>", "0", "Ok"
        stop = lambda it: [f"_0 = {make}::Err(move (({it} as Err).0: E))"]
    else:
        make, number, name = f"std::ops::ControlFlow::<E, {good}>", "0", "Continue"
        stop = lambda it: [f"_0 = {make}::Break(move (({it} as Break).0: E))"]
    go_on = lambda value, into: f"{into} = {make}::{name}({value})"
    return make.replace("::<", "<"), number, name, stop, go_on


# What goes over all items.

body(
    "fold",
    ["I", "B", "F"],
    "B",
    {**ASKS, **CALLS, "a": "(B, Item)"},
    {
        **ask(NEXT, "_1", "item", "done", "head"),
        "item": call("_3", ["move _2", "move " + ITEM], ["B", "Item"], "next", "_2"),
        "next": again("g", "a", "o", "d"),
        "done": ["_0 = move _2", "goto -> @end"],
        **ends("_3", "_1"),
    },
)
body(
    "for_each",
    ["I", "F"],
    "()",
    {**ASKS, **CALLS, "a": "(Item,)"},
    {
        **ask(NEXT, "_1", "item", "end", "head"),
        "item": call("_2", ["move " + ITEM], ["Item"], "next", "_0"),
        "next": again("g", "a", "o", "d"),
        **ends("_2", "_1"),
    },
)
for name in ("all", "any"):
    yes, no = ("false", "true") if name == "all" else ("true", "false")
    body(
        name,
        ["&mut I", "F"],
        "bool",
        {**ASKS, **CALLS, "a": "(Item,)", "b": "bool"},
        {
            **ask(NEXT, "(*_1)", "item", "none", "head"),
            "item": call("_2", ["move " + ITEM], ["Item"], "told", "$b"),
            "told": dead("g", "a")
            + [
                "switchInt(move $b) -> "
                + (
                    "[0: @found, otherwise: @next]"
                    if name == "all"
                    else "[0: @next, otherwise: @found]"
                )
            ],
            "next": again("b", "o", "d"),
            "found": [f"_0 = const {yes}", "goto -> @end"],
            "none": [f"_0 = const {no}", "goto -> @end"],
            **ends("_2"),
        },
    )
body(
    "find",
    ["&mut I", "F"],
    opt("Item"),
    {**ASKS, **CALLS, "p": "&Item", "a": "(&Item,)", "b": "bool"},
    {
        **ask(NEXT, "(*_1)", "item", "none", "head"),
        "item": ["$p = &" + ITEM] + call("_2", ["move $p"], ["&Item"], "told", "$b"),
        "told": dead("g", "p", "a") + ["switchInt(move $b) -> [0: @other, otherwise: @found]"],
        "other": ["drop(" + ITEM + ") " + to("next")],
        "next": again("b", "o", "d"),
        "found": [some("move " + ITEM, "Item"), "goto -> @end"],
        "none": [none("Item"), "goto -> @end"],
        **ends("_2"),
    },
)
body(
    "find_map",
    ["&mut I", "F"],
    opt("B"),
    {**ASKS, **CALLS, "a": "(Item,)"},
    {
        **ask(NEXT, "(*_1)", "item", "none", "head"),
        "item": call("_2", ["move " + ITEM], ["Item"], "told", "_0"),
        "told": dead("g", "a", "o")
        + ["$d = discriminant(_0)", "switchInt(move $d) -> [1: @end, otherwise: @next]"],
        "next": ["StorageDead($d)", "goto -> @head"],
        "none": [none("B"), "goto -> @end"],
        **ends("_2"),
    },
)
body(
    "position",
    ["&mut I", "F"],
    opt("usize"),
    {**ASKS, **CALLS, "a": "(Item,)", "b": "bool", "n": "usize", "s": "(usize, bool)"},
    {
        "start": ["$n = const 0_usize", "goto -> @head"],
        **ask(NEXT, "(*_1)", "item", "none", "head"),
        "item": call("_2", ["move " + ITEM], ["Item"], "told", "$b"),
        "told": dead("g", "a") + ["switchInt(move $b) -> [0: @other, otherwise: @found]"],
        "other": [
            "$s = AddWithOverflow(copy $n, const 1_usize)",
            fits("$n", "const 1_usize", "next"),
        ],
        "next": ["$n = move ($s.0: usize)"] + again("s", "b", "o", "d"),
        "found": [some("copy $n", "usize"), "goto -> @end"],
        "none": [none("usize"), "goto -> @end"],
        **ends("_2"),
    },
)
body(
    "count",
    ["I"],
    "usize",
    {**ASKS, "s": "(usize, bool)"},
    {
        "start": ["_0 = const 0_usize", "goto -> @head"],
        **ask(NEXT, "_1", "item", "end", "head"),
        "item": ["drop(" + ITEM + ") " + to("one")],
        "one": [
            "$s = AddWithOverflow(copy _0, const 1_usize)",
            fits("_0", "const 1_usize", "next"),
        ],
        "next": ["_0 = move ($s.0: usize)"] + again("s", "o", "d"),
        **ends("_1"),
    },
)
body(
    "last",
    ["I"],
    opt("Item"),
    ASKS,
    {
        "start": [none("Item"), "goto -> @head"],
        **ask(NEXT, "_1", "item", "end", "head"),
        "item": ["drop(_0) " + to("next")],
        "next": ["_0 = move $o"] + again("o", "d"),
        **ends("_1"),
    },
)
body(
    "nth",
    ["&mut I", "usize"],
    opt("Item"),
    {**ASKS, "b": "bool"},
    {
        "head": [
            "$b = Eq(copy _2, const 0_usize)",
            "switchInt(move $b) -> [0: @ask, otherwise: @this]",
        ],
        **ask(NEXT, "(*_1)", "item", "none", "ask"),
        "item": ["drop(" + ITEM + ") " + to("next")],
        "next": ["_2 = Sub(copy _2, const 1_usize)"] + again("b", "o", "d"),
        "this": ["$r = &mut (*_1)", "_0 = <I as Iterator>::next(move $r) " + to("end")],
        "none": [none("Item"), "goto -> @end"],
        "end": ["return"],
    },
)
body(
    "reduce",
    ["I", "F"],
    opt("Item"),
    {**ASKS, "m": "Item", **CALLS, "a": "(Item, Item)"},
    {
        **ask(NEXT, "_1", "one", "none", "start"),
        "one": ["$m = move " + ITEM] + again("o", "d"),
        **ask(NEXT, "_1", "item", "done", "head"),
        "item": call("_2", ["move $m", "move " + ITEM], ["Item", "Item"], "next", "$m"),
        "next": again("g", "a", "o", "d"),
        "none": [none("Item"), "goto -> @end"],
        "done": [some("move $m", "Item"), "goto -> @end"],
        **ends("_2", "_1"),
    },
)
ORD = "std::cmp::Ordering"
for name in ("max", "min"):
    # On a tie `max` gives the last, and `min` the first.
    pick = "[1: @keep, otherwise: @take]" if name == "max" else "[1: @take, otherwise: @keep]"
    C = {"x": "&Item", "y": "&Item", "c": ORD, "e": "i8"}
    body(
        name,
        ["I"],
        opt("Item"),
        {**ASKS, "m": "Item", **C},
        {
            **ask(NEXT, "_1", "one", "none", "start"),
            "one": ["$m = move " + ITEM] + again("o", "d"),
            **ask(NEXT, "_1", "item", "done", "head"),
            "item": [
                "$x = &$m",
                "$y = &" + ITEM,
                "$c = <Item as Ord>::cmp(move $x, move $y) " + to("told"),
            ],
            "told": dead("x", "y") + ["$e = discriminant($c)", "switchInt(move $e) -> " + pick],
            "keep": ["drop(" + ITEM + ") " + to("next")],
            "take": ["drop($m) " + to("new")],
            "new": ["$m = move " + ITEM, "goto -> @next"],
            "next": again("e", "c", "o", "d"),
            "none": [none("Item"), "goto -> @end"],
            "done": [some("move $m", "Item"), "goto -> @end"],
            **ends("_1"),
        },
    )
    body(
        name + "_by",
        ["I", "F"],
        opt("Item"),
        {**ASKS, "m": "Item", **C, **CALLS, "a": "(&Item, &Item)"},
        {
            **ask(NEXT, "_1", "one", "none", "start"),
            "one": ["$m = move " + ITEM] + again("o", "d"),
            **ask(NEXT, "_1", "item", "done", "head"),
            "item": ["$x = &$m", "$y = &" + ITEM]
            + call("_2", ["move $x", "move $y"], ["&Item", "&Item"], "told", "$c"),
            "told": dead("g", "a", "x", "y")
            + ["$e = discriminant($c)", "switchInt(move $e) -> " + pick],
            "keep": ["drop(" + ITEM + ") " + to("next")],
            "take": ["drop($m) " + to("new")],
            "new": ["$m = move " + ITEM, "goto -> @next"],
            "next": again("e", "c", "o", "d"),
            "none": [none("Item"), "goto -> @end"],
            "done": [some("move $m", "Item"), "goto -> @end"],
            **ends("_2", "_1"),
        },
    )
    # Each has its key made once.
    body(
        name + "_by_key",
        ["I", "F"],
        opt("Item"),
        {
            **ASKS,
            "m": "Item",
            "k": "B",
            "l": "B",
            "x": "&Item",
            "p": "&B",
            "q": "&B",
            "c": ORD,
            "e": "i8",
            **CALLS,
            "a": "(&Item,)",
        },
        {
            **ask(NEXT, "_1", "one", "none", "start"),
            "one": ["$m = move " + ITEM, "$x = &$m"]
            + call("_2", ["move $x"], ["&Item"], "begin", "$k"),
            "begin": again("g", "a", "x", "o", "d"),
            **ask(NEXT, "_1", "item", "done", "head"),
            "item": ["$x = &" + ITEM] + call("_2", ["move $x"], ["&Item"], "keyed", "$l"),
            "keyed": dead("g", "a", "x")
            + ["$p = &$k", "$q = &$l", "$c = <B as Ord>::cmp(move $p, move $q) " + to("told")],
            "told": dead("p", "q") + ["$e = discriminant($c)", "switchInt(move $e) -> " + pick],
            "keep": ["drop($l) " + to("kept")],
            "kept": ["drop(" + ITEM + ") " + to("next")],
            "take": ["drop($k) " + to("taken")],
            "taken": ["drop($m) " + to("new")],
            "new": ["$k = move $l", "$m = move " + ITEM, "goto -> @next"],
            "next": again("l", "e", "c", "o", "d"),
            "none": [none("Item"), "goto -> @end"],
            "done": ["drop($k) " + to("given")],
            "given": [some("move $m", "Item"), "goto -> @end"],
            **ends("_2", "_1"),
        },
    )

# Of numbers, and of references to them. The second argument is what there is before the first.
for name, op, sign in (("sum", "AddWithOverflow", "+"), ("product", "MulWithOverflow", "*")):
    for by, item in (("", ITEM), ("_behind", "(*" + ITEM + ")")):
        body(
            name + by,
            ["I", "N"],
            "N",
            {**ASKS, "x": "N", "s": "(N, bool)"},
            {
                "start": ["_0 = copy _2", "goto -> @head"],
                **ask(NEXT, "_1", "item", "end", "head"),
                "item": [
                    "$x = copy " + item,
                    f"$s = {op}(copy _0, copy $x)",
                    fits("_0", "copy $x", "next", sign),
                ],
                "next": ["_0 = move ($s.0: N)"] + again("s", "x", "o", "d"),
                **ends("_1"),
            },
        )
body(
    "collect",
    ["I"],
    VI,
    {**ASKS, "v": f"&mut {VI}", "u": "()"},
    {
        "start": ["_0 = Vec::<Item>::new() " + to("head")],
        **ask(NEXT, "_1", "item", "end", "head"),
        "item": [
            "$v = &mut _0",
            "$u = Vec::<Item>::push(move $v, move " + ITEM + ") " + to("next"),
        ],
        "next": again("v", "u", "o", "d"),
        **ends("_1"),
    },
)

# An iterator that says nothing of how many there are.
body(
    "size_hint",
    ["&I"],
    HINT,
    {"m": opt("usize")},
    {"start": [none("usize", "$m"), "_0 = (const 0_usize, move $m)", "return"]},
)
for m, step, other in DIRS:
    adapter(
        "Map",
        "I, F",
        m,
        OUT,
        {**ASKS, **CALLS, "a": "(Item,)", "v": "Out"},
        {
            **ask(step, field(0, "I"), "item", "none", "head"),
            "item": call(field(1, "F"), ["move " + got("o")], ["Item"], "told"),
            "told": [some("move $v", "Out"), "return"],
            **GIVE,
        },
    )
    adapter(
        "Filter",
        "I, F",
        m,
        OUT,
        {**ASKS, **CALLS, "p": "&Item", "a": "(&Item,)", "v": "bool"},
        {
            **ask(step, field(0, "I"), "item", "none", "head"),
            "item": ["$p = &" + got("o")] + call(field(1, "F"), ["move $p"], ["&Item"], "told"),
            "told": dead("g", "p", "a") + ["switchInt(move $v) -> [0: @other, otherwise: @found]"],
            "other": [f'drop({got("o")}) ' + to("next")],
            "next": dead("v", "o", "d") + ["goto -> @head"],
            "found": ["_0 = move $o", "return"],
            **GIVE,
        },
    )
    adapter(
        "FilterMap",
        "I, F",
        m,
        OUT,
        {**ASKS, **CALLS, "a": "(Item,)", "v": OUT},
        {
            **ask(step, field(0, "I"), "item", "none", "head"),
            "item": call(field(1, "F"), ["move " + got("o")], ["Item"], "told"),
            "told": dead("g", "a", "o")
            + ["$d = discriminant($v)", "switchInt(move $d) -> [1: @found, otherwise: @next]"],
            "next": dead("v", "d") + ["goto -> @head"],
            "found": ["_0 = move $v", "return"],
            **GIVE,
        },
    )
    adapter(
        "Inspect",
        "I, F",
        m,
        OUT,
        {**ASKS, **CALLS, "p": "&Item", "a": "(&Item,)", "v": "()"},
        {
            **ask(step, field(0, "I"), "item", "none", "head"),
            "item": ["$p = &" + got("o")] + call(field(1, "F"), ["move $p"], ["&Item"], "told"),
            "told": ["_0 = move $o", "return"],
            **GIVE,
        },
    )
    adapter(
        "Rev",
        "I",
        m,
        OUT,
        {"r": "&mut I"},
        {
            "head": ["$r = &mut " + field(0, "I"), f'_0 = {other%"I"}(move $r) ' + to("end")],
            "end": ["return"],
        },
    )
    adapter(
        "Copied",
        "I",
        m,
        OUT,
        ASKS,
        {
            **ask(step, field(0, "I"), "item", "none", "head"),
            "item": [some(f'copy (*{got("o")})', "Out"), "return"],
            **GIVE,
        },
    )
    adapter(
        "Cloned",
        "I",
        m,
        OUT,
        {**ASKS, "v": "Out"},
        {
            **ask(step, field(0, "I"), "item", "none", "head"),
            "item": [f'$v = <Out as Clone>::clone(copy {got("o")}) ' + to("told")],
            "told": [some("move $v", "Out"), "return"],
            **GIVE,
        },
    )
    # Of two, the one that is asked first is let go at its end, and the other one is not.
    (a, A), (b, J) = ((0, "I"), (1, "J")) if m == "next" else ((1, "J"), (0, "I"))
    adapter(
        "Chain",
        "I, J",
        m,
        OUT,
        {"d": "isize", "r": f"&mut {A}", "o": OUT, "s": f"&mut {J}"},
        {
            "start": [
                f"$d = discriminant({field(a,opt(A))})",
                "switchInt(move $d) -> [1: @first, otherwise: @second]",
            ],
            **ask(step, f"(({field(a,opt(A))} as Some).0: {A})", "found", "over", "first", I=A),
            "found": ["_0 = move $o", "return"],
            **clear(field(a, opt(A)), A, "second", "over"),
            "second": [
                f"$d = discriminant({field(b,opt(J))})",
                "switchInt(move $d) -> [1: @last, otherwise: @none]",
            ],
            "last": [
                f"$s = &mut (({field(b,opt(J))} as Some).0: {J})",
                f"_0 = {step%J}(move $s) " + to("end"),
            ],
            **GIVE,
        },
    )
    # What implements `FusedIterator` is not let go at its end, and asked again.
    for kept in ("", "_kept"):
        adapter(
            "Fuse",
            "I",
            m + kept,
            OUT,
            {**ASKS},
            {
                "start": [
                    f'$d = discriminant({field(0,opt("I"))})',
                    "switchInt(move $d) -> [1: @first, otherwise: @none]",
                ],
                **ask(
                    step,
                    f'(({field(0,opt("I"))} as Some).0: I)',
                    "found",
                    "over" if not kept else "none",
                    "first",
                ),
                "found": ["_0 = move $o", "return"],
                **(clear(field(0, opt("I")), "I", "none", "over") if not kept else {}),
                **GIVE,
            },
        )
        for n, ps, P in (("FlatMap", "I, U, F", MAPPED), ("Flatten", "I", "I")):
            f_, l_ = (1, 2) if m == "next" else (2, 1)
            adapter(
                n,
                ps,
                m + kept,
                OUT,
                {
                    "d": "isize",
                    "r": "&mut Inner",
                    "o": OUT,
                    "s": f"&mut {P}",
                    "p": opt("U"),
                    "j": "Inner",
                },
                {
                    "head": [
                        f"$d = discriminant({field(f_,INNER)})",
                        "switchInt(move $d) -> [1: @near, otherwise: @more]",
                    ],
                    **ask(
                        step,
                        f"(({field(f_,INNER)} as Some).0: Inner)",
                        "found",
                        "over",
                        "near",
                        I="Inner",
                    ),
                    "found": ["_0 = move $o", "return"],
                    "over": [f"drop({field(f_,INNER)}) " + to("overed")],
                    "overed": dead("o") + [none("Inner", field(f_, INNER)), "goto -> @more"],
                    "more": [
                        f"$d = discriminant({field(0,opt(P))})",
                        "switchInt(move $d) -> [1: @outer, otherwise: @far]",
                    ],
                    **ask(
                        step,
                        f"(({field(0,opt(P))} as Some).0: {P})",
                        "item",
                        "done" if not kept else "far",
                        "outer",
                        o="p",
                        r="s",
                        I=P,
                    ),
                    "item": [
                        f'$j = <U as IntoIterator>::into_iter(move {got("p","U")}) ' + to("made")
                    ],
                    "made": [some("move $j", "Inner", field(f_, INNER))]
                    + dead("j", "p", "d")
                    + ["goto -> @head"],
                    **(clear(field(0, opt(P)), P, "far", "done") if not kept else {}),
                    "far": [
                        f"$d = discriminant({field(l_,INNER)})",
                        "switchInt(move $d) -> [1: @last, otherwise: @none]",
                    ],
                    **ask(
                        step,
                        f"(({field(l_,INNER)} as Some).0: Inner)",
                        "given",
                        "gone",
                        "last",
                        I="Inner",
                    ),
                    "given": ["_0 = move $o", "return"],
                    **clear(field(l_, INNER), "Inner", "none", "gone"),
                    **GIVE,
                },
            )

# How many it counted before it was over is for the library to choose.
LEFT = {"over": ["$n = copy " + field(1), field(1) + " = up_to(copy $n) " + to("none")]}
adapter(
    "Enumerate",
    "I",
    "next",
    OUT,
    {**ASKS, "i": "usize", "s": "(usize, bool)", "t": "(usize, Item)", "n": "usize"},
    {
        **ask(DIRS[0][1], field(0, "I"), "item", "over", "head"),
        **LEFT,
        "item": [
            "$i = copy " + field(1),
            "$s = AddWithOverflow(copy $i, const 1_usize)",
            fits("$i", "const 1_usize", "one"),
        ],
        "one": [
            field(1) + " = move ($s.0: usize)",
            "$t = (copy $i, move " + got("o") + ")",
            some("move $t", "Out"),
            "return",
        ],
        **GIVE,
    },
)
adapter(
    "Take",
    "I",
    "next",
    OUT,
    {**ASKS, "b": "bool", "n": "usize"},
    {
        "start": [
            f"$b = Eq(copy {field(1)}, const 0_usize)",
            "switchInt(move $b) -> [0: @head, otherwise: @none]",
        ],
        **ask(NEXT, field(0, "I"), "item", "over", "head"),
        **LEFT,
        "item": [f"{field(1)} = Sub(copy {field(1)}, const 1_usize)", "_0 = move $o", "return"],
        **GIVE,
    },
)
adapter(
    "Skip",
    "I",
    "next",
    OUT,
    {"b": "bool", "r": "&mut I", "n": "usize"},
    {
        "head": [
            "$n = copy " + field(1),
            "$b = Eq(copy $n, const 0_usize)",
            "$r = &mut " + field(0, "I"),
            "switchInt(move $b) -> [0: @some, otherwise: @one]",
        ],
        "some": [
            field(1) + " = const 0_usize",
            "_0 = <I as Iterator>::nth(move $r, copy $n) " + to("end"),
        ],
        "one": [f'_0 = {NEXT%"I"}(move $r) ' + to("end")],
        "end": ["return"],
    },
)
adapter(
    "StepBy",
    "I",
    "next",
    OUT,
    {"b": "bool", "r": "&mut I"},
    {
        "head": [
            "$b = copy " + field(2, "bool"),
            "$r = &mut " + field(0, "I"),
            "switchInt(move $b) -> [0: @later, otherwise: @first]",
        ],
        "first": [
            field(2, "bool") + " = const false",
            "_0 = <I as Iterator>::nth(move $r, const 0_usize) " + to("end"),
        ],
        "later": [f"_0 = <I as Iterator>::nth(move $r, copy {field(1)}) " + to("end")],
        "end": ["return"],
    },
)
adapter(
    "Zip",
    "I, J",
    "next",
    OUT,
    {**ASKS, "s": "&mut J", "q": opt("Other"), "t": "(Item, Other)"},
    {
        **ask(NEXT, field(0, "I"), "item", "none", "head"),
        **ask(NEXT, field(1, "J"), "both", "one", "item", o="q", r="s", I="J"),
        "both": [
            "$t = (move " + got("o") + ", move " + got("q", "Other") + ")",
            some("move $t", "Out"),
            "return",
        ],
        "one": [f'drop({got("o")}) ' + to("none")],
        **GIVE,
    },
)
adapter(
    "TakeWhile",
    "I, F",
    "next",
    OUT,
    {**ASKS, **CALLS, "p": "&Item", "a": "(&Item,)", "v": "bool"},
    {
        "start": [
            "$v = copy " + field(1, "bool"),
            "switchInt(move $v) -> [0: @head, otherwise: @none]",
        ],
        **ask(NEXT, field(0, "I"), "item", "none", "head"),
        "item": ["$p = &" + got("o")] + call(field(2, "F"), ["move $p"], ["&Item"], "told"),
        "told": ["switchInt(move $v) -> [0: @stop, otherwise: @found]"],
        "stop": [field(1, "bool") + " = const true", f'drop({got("o")}) ' + to("none")],
        "found": ["_0 = move $o", "return"],
        **GIVE,
    },
)
adapter(
    "SkipWhile",
    "I, F",
    "next",
    OUT,
    {**ASKS, **CALLS, "p": "&Item", "a": "(&Item,)", "v": "bool"},
    {
        **ask(NEXT, field(0, "I"), "item", "none", "head"),
        "item": [
            "$v = copy " + field(1, "bool"),
            "switchInt(move $v) -> [0: @test, otherwise: @found]",
        ],
        "test": ["$p = &" + got("o")] + call(field(2, "F"), ["move $p"], ["&Item"], "told"),
        "told": dead("g", "p", "a") + ["switchInt(move $v) -> [0: @passed, otherwise: @other]"],
        "other": [f'drop({got("o")}) ' + to("next")],
        "next": dead("v", "o", "d") + ["goto -> @head"],
        "passed": [field(1, "bool") + " = const true", "goto -> @found"],
        "found": ["_0 = move $o", "return"],
        **GIVE,
    },
)
adapter(
    "MapWhile",
    "I, F",
    "next",
    OUT,
    {**ASKS, **CALLS, "a": "(Item,)"},
    {
        **ask(NEXT, field(0, "I"), "item", "none", "head"),
        "item": call(field(1, "F"), ["move " + got("o")], ["Item"], "end", "_0"),
        **GIVE,
    },
)
adapter(
    "Scan",
    "I, S, F",
    "next",
    OUT,
    {**ASKS, **CALLS, "q": "&mut S", "a": "(&mut S, Item)"},
    {
        **ask(NEXT, field(0, "I"), "item", "none", "head"),
        "item": ["$q = &mut " + field(2, "S")]
        + call(field(1, "F"), ["move $q", "move " + got("o")], ["&mut S", "Item"], "end", "_0"),
        **GIVE,
    },
)
adapter(
    "Cycle",
    "I",
    "next",
    OUT,
    {**ASKS, "c": "&I", "n": "I"},
    {
        **ask(NEXT, field(1, "I"), "found", "over", "head"),
        "found": ["_0 = move $o", "return"],
        "over": ["$c = &" + field(0, "I"), "$n = <I as Clone>::clone(move $c) " + to("made")],
        "made": [f'drop({field(1,"I")}) ' + to("gone")],
        "gone": [
            field(1, "I") + " = move $n",
            "$r = &mut " + field(1, "I"),
            f'_0 = {NEXT%"I"}(move $r) ' + to("end"),
        ],
        "end": ["return"],
    },
)
O2 = opt("Out")
PEEKED = field(1, opt(O2))
HELD = f"(({PEEKED} as Some).0: {O2})"
adapter(
    "Peekable",
    "I",
    "next",
    OUT,
    {"r": "&mut I", "d": "isize"},
    {
        "head": [
            f"$d = discriminant({PEEKED})",
            "switchInt(move $d) -> [1: @held, otherwise: @ask]",
        ],
        "held": [f"_0 = move {HELD}", none(O2, PEEKED), "return"],
        "ask": ["$r = &mut " + field(0, "I"), f'_0 = {NEXT%"I"}(move $r) ' + to("end")],
        "end": ["return"],
    },
)
adapter(
    "Peekable",
    "I",
    "next_back",
    OUT,
    {**ASKS},
    {
        "head": [
            f"$d = discriminant({PEEKED})",
            "switchInt(move $d) -> [1: @held, otherwise: @ask]",
        ],
        "held": [
            f"$d = discriminant({HELD})",
            "switchInt(move $d) -> [1: @some, otherwise: @none]",
        ],
        **ask(BACK, field(0, "I"), "found", "this", "some"),
        "found": ["_0 = move $o", "return"],
        "this": [f"_0 = move {HELD}", none("Out", HELD), "return"],
        "ask": ["$r = &mut " + field(0, "I"), f'_0 = {BACK%"I"}(move $r) ' + to("end")],
        **GIVE,
    },
)
for m, ref in (("peek", "&"), ("peek_mut", "&mut ")):
    adapter(
        "Peekable",
        "I",
        m,
        opt(ref + "Out"),
        {**ASKS, "v": ref + O2, "p": ref + "Out"},
        {
            "head": [
                f"$d = discriminant({PEEKED})",
                "switchInt(move $d) -> [1: @there, otherwise: @ask]",
            ],
            "ask": ["$r = &mut " + field(0, "I"), f'$o = {NEXT%"I"}(move $r) ' + to("put")],
            "put": [some("move $o", O2, PEEKED), "goto -> @there"],
            "there": [
                f"$v = {ref}{HELD}",
                "$d = discriminant((*$v))",
                "switchInt(move $d) -> [1: @some, otherwise: @none]",
            ],
            "some": [f"$p = {ref}(((*$v) as Some).0: Out)", some("move $p", ref + "Out"), "return"],
            "none": [none(ref + "Out"), "return"],
        },
    )
PEEK = adapter_of("Peekable", "I")


def at_once(method, ret, start, one, locs, told):
    """A method that goes over all that is left, which asks what it goes over for the rest."""
    adapter(
        "Peekable",
        "I",
        method,
        ret,
        {"r": "&mut I", "d": "isize", **locs},
        {
            "start": [
                start,
                f"$d = discriminant({PEEKED})",
                "switchInt(move $d) -> [1: @held, otherwise: @ask]",
            ],
            "held": [
                f"$d = discriminant({HELD})",
                "switchInt(move $d) -> [1: @one, otherwise: @none]",
            ],
            "one": [one, none(O2, PEEKED), "goto -> @ask"],
            "none": [none(O2, PEEKED), "goto -> @end"],
            "ask": [
                "$r = &mut " + field(0, "I"),
                f"$o = <&mut I as Iterator>::{method}(move $r) " + to("told"),
            ],
            **told,
            "end": ["return"],
        },
    )
    body(
        f"Peekable::{method}_owned",
        [PEEK],
        ret,
        {"r": f"&mut {PEEK}"},
        {
            "start": [
                "$r = &mut _1",
                f"_0 = <&mut {PEEK} as Iterator>::{method}(move $r) " + to("end"),
            ],
            **ends("_1"),
        },
    )


at_once(
    "last",
    OUT,
    none("Out"),
    f"_0 = move {HELD}",
    {"o": OUT},
    {
        "told": ["$d = discriminant($o)", "switchInt(move $d) -> [1: @more, otherwise: @end]"],
        "more": ["_0 = move $o", "goto -> @end"],
    },
)
at_once(
    "count",
    "usize",
    "_0 = const 0_usize",
    "_0 = const 1_usize",
    {"o": "usize", "s": "(usize, bool)"},
    {
        "told": ["$s = AddWithOverflow(copy _0, copy $o)", fits("_0", "copy $o", "sum")],
        "sum": ["_0 = move ($s.0: usize)", "goto -> @end"],
    },
)
adapter(
    "Peekable",
    "I",
    "next_if",
    OUT,
    {"r": f"&mut {PEEK}", "o": OUT, "d": "isize", "p": "&Out", "a": "(&Out,)", "v": "bool"},
    {
        "start": ["$r = &mut (*_1)", f"$o = <{PEEK} as Iterator>::next(move $r) " + to("got")],
        "got": ["$d = discriminant($o)", "switchInt(move $d) -> [1: @item, otherwise: @unused]"],
        "item": [
            "$p = &" + got("o", "Out"),
            "$a = (move $p,)",
            "$v = <F as FnOnce<(&Out,)>>::call_once(move _2, move $a) " + to("told"),
        ],
        "told": ["switchInt(move $v) -> [0: @put, otherwise: @found]"],
        "found": ["_0 = move $o", "return"],
        "unused": ["drop(_2) " + to("put")],
        "put": [some("move $o", O2, PEEKED), "goto -> @none"],
        "none": [none("Out"), "return"],
    },
    ["F"],
)
adapter(
    "Peekable",
    "I",
    "next_if_eq",
    OUT,
    {"r": f"&mut {PEEK}", "o": OUT, "d": "isize", "p": "&Out", "v": "bool"},
    {
        "start": ["$r = &mut (*_1)", f"$o = <{PEEK} as Iterator>::next(move $r) " + to("got")],
        "got": ["$d = discriminant($o)", "switchInt(move $d) -> [1: @item, otherwise: @put]"],
        "item": [
            "$p = &" + got("o", "Out"),
            "$v = <Out as PartialEq<F>>::eq(move $p, copy _2) " + to("told"),
        ],
        "told": ["switchInt(move $v) -> [0: @put, otherwise: @found]"],
        "found": ["_0 = move $o", "return"],
        "put": [some("move $o", O2, PEEKED), "goto -> @none"],
        "none": [none("Out"), "return"],
    },
    ["&F"],
)
for m in ("next", "next_back"):
    adapter(
        "Repeat",
        "Out",
        m,
        OUT,
        {"c": "&Out", "v": "Out"},
        {
            "head": [
                "$c = &" + field(0, "Out"),
                "$v = <Out as Clone>::clone(move $c) " + to("told"),
            ],
            "told": [some("move $v", "Out"), "return"],
        },
    )
adapter(
    "RepeatWith",
    "F",
    "next",
    OUT,
    {**CALLS, "a": "()", "v": "Out"},
    {
        "head": [
            "$g = &mut " + field(0, "F"),
            "$a = ()",
            "$v = <F as FnMut<()>>::call_mut(move $g, move $a) " + to("told"),
        ],
        "told": [some("move $v", "Out"), "return"],
    },
)
adapter(
    "Successors",
    "Out, F",
    "next",
    OUT,
    {"d": "isize", "x": "Out", **CALLS, "p": "&Out", "a": "(&Out,)", "v": OUT},
    {
        "head": [
            f"$d = discriminant({field(0,OUT)})",
            "switchInt(move $d) -> [1: @some, otherwise: @none]",
        ],
        "some": [
            f"$x = move (({field(0,OUT)} as Some).0: Out)",
            none("Out", field(0, OUT)),
            "$p = &$x",
        ]
        + call(field(1, "F"), ["move $p"], ["&Out"], "told"),
        "told": [f"{field(0,OUT)} = move $v", some("move $x", "Out"), "return"],
        "none": [none("Out"), "return"],
    },
)

# What makes them.
for m, n in (
    ("map", "Map"),
    ("filter", "Filter"),
    ("filter_map", "FilterMap"),
    ("inspect", "Inspect"),
    ("map_while", "MapWhile"),
):
    make(m, ["I", "F"], n, "I, F", ["move _1", "move _2"])
for m, n in (("take_while", "TakeWhile"), ("skip_while", "SkipWhile")):
    make(m, ["I", "F"], n, "I, F", ["move _1", "const false", "move _2"])
for m, n in (("rev", "Rev"), ("copied", "Copied"), ("cloned", "Cloned")):
    make(m, ["I"], n, "I", ["move _1"])
make("enumerate", ["I"], "Enumerate", "I", ["move _1", "const 0_usize"])
for m, n in (("take", "Take"), ("skip", "Skip")):
    make(m, ["I", "usize"], n, "I", ["move _1", "move _2"])
make(
    "step_by",
    ["I", "usize"],
    "StepBy",
    "I",
    ["move _1", "move $n", "const true"],
    {"b": "bool", "n": "usize"},
    {
        "start": [
            "$b = Ne(copy _2, const 0_usize)",
            'assert(copy $b, "assertion failed: step != 0") -> [success: @some, unwind continue]',
        ],
        "some": ["$n = Sub(copy _2, const 1_usize)", "goto -> @make"],
    },
)
make(
    "zip",
    ["I", "U"],
    "Zip",
    "I, J",
    ["move _1", "move $j"],
    {"j": "J"},
    {"start": ["$j = <U as IntoIterator>::into_iter(move _2) " + to("make")]},
)
make(
    "chain",
    ["I", "U"],
    "Chain",
    "I, J",
    ["move $a", "move $b"],
    {"j": "J", "a": opt("I"), "b": opt("J")},
    {
        "start": ["$j = <U as IntoIterator>::into_iter(move _2) " + to("some")],
        "some": [some("move _1", "I", "$a"), some("move $j", "J", "$b"), "goto -> @make"],
    },
)
make("scan", ["I", "S", "F"], "Scan", "I, S, F", ["move _1", "move _3", "move _2"])
make(
    "cycle",
    ["I"],
    "Cycle",
    "I",
    ["move $n", "move _1"],
    {"c": "&I", "n": "I"},
    {"start": ["$c = &_1", "$n = <I as Clone>::clone(move $c) " + to("make")]},
)
make(
    "peekable",
    ["I"],
    "Peekable",
    "I",
    ["move _1", "move $n"],
    {"n": opt(OUT)},
    {"start": [none(OUT, "$n"), "goto -> @make"]},
)
make(
    "fuse",
    ["I"],
    "Fuse",
    "I",
    ["move $a"],
    {"a": opt("I")},
    {"start": [some("move _1", "I", "$a"), "goto -> @make"]},
)
make(
    "flat_map",
    ["I", "F"],
    "FlatMap",
    "I, U, F",
    ["move $a", "move $b", "move $c"],
    {"m": MAPPED, "a": opt(MAPPED), "b": opt("Inner"), "c": opt("Inner")},
    {
        "start": ["$m = <I as Iterator>::map::<U, F>(move _1, move _2) " + to("some")],
        "some": [
            some("move $m", MAPPED, "$a"),
            none("Inner", "$b"),
            none("Inner", "$c"),
            "goto -> @make",
        ],
    },
)
make(
    "flatten",
    ["I"],
    "Flatten",
    "I",
    ["move $a", "move $b", "move $c"],
    {"a": opt("I"), "b": opt("Inner"), "c": opt("Inner")},
    {
        "start": [
            some("move _1", "I", "$a"),
            none("Inner", "$b"),
            none("Inner", "$c"),
            "goto -> @make",
        ]
    },
)
make("repeat", ["Out"], "Repeat", "Out", ["move _1"])
make("repeat_with", ["F"], "RepeatWith", "F", ["move _1"])
make("successors", [OUT, "F"], "Successors", "Out, F", ["move _1", "move _2"])

# One that is only lent.
body(
    "next",
    ["&mut &mut I"],
    opt("Item"),
    {"r": "&mut I"},
    {"head": ["$r = &mut (*(*_1))", f'_0 = {NEXT%"I"}(move $r) ' + to("end")], "end": ["return"]},
)
body(
    "next_back",
    ["&mut &mut I"],
    opt("Item"),
    {"r": "&mut I"},
    {"head": ["$r = &mut (*(*_1))", f'_0 = {BACK%"I"}(move $r) ' + to("end")], "end": ["return"]},
)

# How many there are at least and at most.
ASK_H = "<%s as Iterator>::size_hint(move $r) "
for n, ps in (
    ("Map", "I, F"),
    ("Enumerate", "I"),
    ("Rev", "I"),
    ("Copied", "I"),
    ("Cloned", "I"),
    ("Inspect", "I, F"),
):
    hint(n, ps, HINTS, {"head": inner(field(0, "I"), "end"), "end": ["_0 = move $h", "return"]})
for n, ps in (
    ("Filter", "I, F"),
    ("FilterMap", "I, F"),
    ("SkipWhile", "I, F"),
    ("MapWhile", "I, F"),
    ("Scan", "I, S, F"),
):
    hint(
        n,
        ps,
        {**HINTS, "u": MOST},
        {
            "head": inner(field(0, "I"), "end"),
            "end": [f"$u = copy {UPPER}", "_0 = (const 0_usize, move $u)", "return"],
        },
    )
hint(
    "TakeWhile",
    "I, F",
    {**HINTS, "u": MOST, "b": "bool"},
    {
        "start": [
            "$b = copy " + field(1, "bool"),
            "switchInt(move $b) -> [0: @head, otherwise: @over]",
        ],
        "head": inner(field(0, "I"), "end"),
        "end": [f"$u = copy {UPPER}", "_0 = (const 0_usize, move $u)", "return"],
        "over": NOTHING,
    },
)
hint(
    "Take",
    "I",
    {**HINTS, "u": MOST, "b": "bool", "d": "isize", "n": "usize", "m": "usize", "l": "usize"},
    {
        "start": [
            f"$n = copy {field(1)}",
            "$b = Eq(copy $n, const 0_usize)",
            "switchInt(move $b) -> [0: @head, otherwise: @over]",
        ],
        "head": inner(field(0, "I"), "least"),
        "least": ["$l = " + MIN % ("copy " + LOWER, "copy $n") + to("most")],
        "most": [
            f"$d = discriminant({UPPER})",
            "switchInt(move $d) -> [1: @some, otherwise: @end]",
        ],
        "some": [
            f"$m = copy (({UPPER} as Some).0: usize)",
            "$n = " + MIN % ("copy $m", "copy $n") + to("end"),
        ],
        "end": [some("copy $n", "usize", "$u"), "_0 = (copy $l, move $u)", "return"],
        "over": NOTHING,
    },
)
hint(
    "Skip",
    "I",
    {**HINTS, "u": MOST, "d": "isize", "n": "usize", "m": "usize", "l": "usize"},
    {
        "head": [f"$n = copy {field(1)}"] + inner(field(0, "I"), "least"),
        "least": ["$l = " + SAT % ("sub", "copy " + LOWER, "copy $n") + to("most")],
        "most": [
            f"$d = discriminant({UPPER})",
            "switchInt(move $d) -> [1: @some, otherwise: @none]",
        ],
        "some": [
            f"$m = " + SAT % ("sub", f"copy (({UPPER} as Some).0: usize)", "copy $n") + to("there")
        ],
        "there": [some("copy $m", "usize", "$u"), "goto -> @end"],
        "none": [none("usize", "$u"), "goto -> @end"],
        "end": ["_0 = (copy $l, move $u)", "return"],
    },
)
of_two = {**HINTS, "s": "&J", "k": HINT, "u": MOST, "d": "isize", "m": "usize", "l": "usize"}
hint(
    "Zip",
    "I, J",
    of_two,
    {
        "head": inner(field(0, "I"), "other"),
        "other": inner(field(1, "J"), "least", "J", "s", "k"),
        "least": ["$l = " + MIN % ("copy " + LOWER, "copy " + LOWER2) + to("most")],
        "most": [
            f"$d = discriminant({UPPER})",
            "switchInt(move $d) -> [1: @some, otherwise: @none]",
        ],
        "some": [
            f"$d = discriminant({UPPER2})",
            "switchInt(move $d) -> [1: @both, otherwise: @first]",
        ],
        "both": ["$m = " + MIN % (at_most(UPPER), at_most(UPPER2)) + to("there")],
        "there": [some("copy $m", "usize", "$u"), "goto -> @end"],
        "first": [f"$u = copy {UPPER}", "goto -> @end"],
        "none": [f"$u = copy {UPPER2}", "goto -> @end"],
        "end": ["_0 = (copy $l, move $u)", "return"],
    },
)
A_, B_ = field(0, opt("I")), field(1, opt("J"))
hint(
    "Chain",
    "I, J",
    of_two,
    {
        "start": [
            f"$d = discriminant({A_})",
            "switchInt(move $d) -> [1: @first, otherwise: @second]",
        ],
        "first": inner(f"(({A_} as Some).0: I)", "more"),
        "more": [f"$d = discriminant({B_})", "switchInt(move $d) -> [1: @both, otherwise: @one]"],
        "one": ["_0 = move $h", "return"],
        "second": [
            f"$d = discriminant({B_})",
            "switchInt(move $d) -> [1: @last, otherwise: @over]",
        ],
        "last": inner(f"(({B_} as Some).0: J)", "other", "J", "s", "k"),
        "other": ["_0 = move $k", "return"],
        "both": inner(f"(({B_} as Some).0: J)", "least", "J", "s", "k"),
        "least": ["$l = " + SAT % ("add", "copy " + LOWER, "copy " + LOWER2) + to("most")],
        "most": [
            f"$d = discriminant({UPPER})",
            "switchInt(move $d) -> [1: @some, otherwise: @none]",
        ],
        "some": [
            f"$d = discriminant({UPPER2})",
            "switchInt(move $d) -> [1: @sum, otherwise: @none]",
        ],
        "sum": ["$u = " + OVER % (at_most(UPPER), at_most(UPPER2)) + to("end")],
        "none": [none("usize", "$u"), "goto -> @end"],
        "end": ["_0 = (copy $l, move $u)", "return"],
        "over": NOTHING,
    },
)
hint(
    "Fuse",
    "I",
    {**HINTS, "u": MOST, "d": "isize"},
    {
        "start": [
            f"$d = discriminant({A_})",
            "switchInt(move $d) -> [1: @first, otherwise: @over]",
        ],
        "first": inner(f"(({A_} as Some).0: I)", "end"),
        "end": ["_0 = move $h", "return"],
        "over": NOTHING,
    },
)

# Where each gives one at most there can be as many as there are of them.
for n, ps, P in (("FlatMap", "I, U, F", MAPPED), ("Flatten", "I", "I")):
    A1 = field(0, opt(P))
    body(
        f"{n}::size_hint_one",
        [f"&{adapter_of(n,ps)}"],
        HINT,
        {"r": f"&{P}", "h": HINT, "u": MOST, "d": "isize"},
        {
            "start": [
                f"$d = discriminant({A1})",
                "switchInt(move $d) -> [1: @first, otherwise: @over]",
            ],
            "first": inner(f"(({A1} as Some).0: {P})", "end", P),
            "end": [f"$u = copy {UPPER}", "_0 = (const 0_usize, move $u)", "return"],
            "over": NOTHING,
        },
    )
hint(
    "Peekable",
    "I",
    {**HINTS, "u": MOST, "d": "isize", "n": "usize", "l": "usize"},
    {
        "start": [
            f"$n = const 0_usize",
            f"$d = discriminant({PEEKED})",
            "switchInt(move $d) -> [1: @held, otherwise: @head]",
        ],
        "held": [
            "$n = const 1_usize",
            f"$d = discriminant({HELD})",
            "switchInt(move $d) -> [1: @head, otherwise: @over]",
        ],
        "head": inner(field(0, "I"), "least"),
        "least": ["$l = " + SAT % ("add", "copy " + LOWER, "copy $n") + to("most")],
        "most": [
            f"$d = discriminant({UPPER})",
            "switchInt(move $d) -> [1: @some, otherwise: @none]",
        ],
        "some": ["$u = " + OVER % (at_most(UPPER), "copy $n") + to("end")],
        "none": [none("usize", "$u"), "goto -> @end"],
        "end": ["_0 = (copy $l, move $u)", "return"],
        "over": NOTHING,
    },
)

# How `Vec` is made of an iterator that says how many there are: it asks for that whenever there

# is no room.
body(
    "collect_asked",
    ["I"],
    VI,
    {
        **ASKS,
        "h": HINT,
        "c": "&I",
        "n": "usize",
        "v": f"&mut {VI}",
        "w": f"&{VI}",
        "l": "usize",
        "m": "usize",
        "b": "bool",
        "u": "()",
    },
    {
        "start": ["_0 = Vec::<Item>::new() " + to("head")],
        **ask(NEXT, "_1", "item", "end", "head"),
        "item": ["$w = &_0", "$l = Vec::<Item>::len(copy $w) " + to("len")],
        "len": ["switchInt(copy $l) -> [0: @grow, otherwise: @some]"],
        "some": ["$m = Vec::<Item>::capacity(copy $w) " + to("full")],
        "full": ["$b = Eq(copy $l, copy $m)", "switchInt(move $b) -> [0: @push, otherwise: @grow]"],
        "grow": ["$c = &_1", "$h = <I as Iterator>::size_hint(copy $c) " + to("grown")],
        "grown": ["$n = " + SAT % ("add", "copy " + LOWER, "const 1_usize") + to("reserve")],
        "reserve": ["$v = &mut _0", "$u = Vec::<Item>::reserve(move $v, copy $n) " + to("push")],
        "push": [
            "$v = &mut _0",
            "$u = Vec::<Item>::push(move $v, move " + got("o") + ") " + to("pushed"),
        ],
        "pushed": dead("v", "w", "c", "h", "n", "m", "l", "b", "u", "o", "d") + ["goto -> @head"],
        "end": ["drop(_1) " + to("gone")],
        "gone": ["return"],
    },
)

SAME = 'assert(copy $b, "assertion `left == right` failed") -> [success: @end, unwind continue]'

# `ExactSizeIterator::len`, which wants both to be the same.
body(
    "len",
    ["&I"],
    "usize",
    {"h": HINT, "d": "isize", "n": "usize", "b": "bool"},
    {
        "start": ["$h = <I as Iterator>::size_hint(copy _1) " + to("most")],
        "most": [
            f"_0 = copy {LOWER}",
            f"$d = discriminant({UPPER})",
            "switchInt(move $d) -> [1: @some, otherwise: @wrong]",
        ],
        "some": [
            f"$n = {at_most(UPPER)}",
            "$b = Eq(copy $n, copy _0)",
            SAME,
        ],
        "wrong": [
            "$b = const false",
            SAME,
        ],
        "end": ["return"],
    },
)

# What is in the first and in the last one, and more if there can be another one between.
for n, ps, P in (("FlatMap", "I, U, F", MAPPED), ("Flatten", "I", "I")):
    X_, F_, L_ = field(0, opt(P)), field(1, INNER), field(2, INNER)
    HP = f"(($m.1: {MOST}) as Some).0: usize"
    hint(
        n,
        ps,
        {
            "h": HINT,
            "k": HINT,
            "m": HINT,
            "r": "&Inner",
            "s": f"&{P}",
            "u": MOST,
            "d": "isize",
            "l": "usize",
            "n": "usize",
        },
        {
            "start": [
                f"$d = discriminant({F_})",
                "switchInt(move $d) -> [1: @front, otherwise: @no_front]",
            ],
            "front": inner(f"(({F_} as Some).0: Inner)", "fronted", "Inner"),
            "no_front": nothing_in("h", "fronted"),
            "fronted": [
                f"$d = discriminant({L_})",
                "switchInt(move $d) -> [1: @back, otherwise: @no_back]",
            ],
            "back": inner(f"(({L_} as Some).0: Inner)", "backed", "Inner", "r", "k"),
            "no_back": nothing_in("k", "backed"),
            "backed": ["$l = " + SAT % ("add", "copy " + LOWER, "copy " + LOWER2) + to("outer")],
            "outer": [
                f"$d = discriminant({X_})",
                "switchInt(move $d) -> [1: @more, otherwise: @no_more]",
            ],
            "more": inner(f"(({X_} as Some).0: {P})", "all", P, "s", "m"),
            "no_more": nothing_in("m", "all"),
            "all": [
                "$n = copy ($m.0: usize)",
                "switchInt(move $n) -> [0: @none_least, otherwise: @open]",
            ],
            "none_least": [
                f"$d = discriminant(($m.1: {MOST}))",
                "switchInt(move $d) -> [1: @some_most, otherwise: @open]",
            ],
            "some_most": [
                f"$n = copy ({HP})",
                "switchInt(move $n) -> [0: @near, otherwise: @open]",
            ],
            "near": [
                f"$d = discriminant({UPPER})",
                "switchInt(move $d) -> [1: @near_too, otherwise: @open]",
            ],
            "near_too": [
                f"$d = discriminant({UPPER2})",
                "switchInt(move $d) -> [1: @sum, otherwise: @open]",
            ],
            "sum": ["$u = " + OVER % (at_most(UPPER), at_most(UPPER2)) + to("end")],
            "open": [none("usize", "$u"), "goto -> @end"],
            "end": ["_0 = (copy $l, move $u)", "return"],
        },
    )
hint(
    "Cycle",
    "I",
    {**HINTS, "u": MOST, "d": "isize", "n": "usize"},
    {
        "head": inner(field(0, "I"), "least"),
        "least": [f"$n = copy {LOWER}", "switchInt(move $n) -> [0: @none, otherwise: @many]"],
        "none": [
            f"$d = discriminant({UPPER})",
            "switchInt(move $d) -> [1: @some, otherwise: @open]",
        ],
        "some": [f"$n = {at_most(UPPER)}", "switchInt(move $n) -> [0: @over, otherwise: @open]"],
        "over": NOTHING,
        "open": [none("usize", "$u"), "_0 = (const 0_usize, move $u)", "return"],
        "many": [none("usize", "$u"), "_0 = (const usize::MAX, move $u)", "return"],
    },
)
for n, ps in (("Repeat", "Out"), ("RepeatWith", "F")):
    hint(
        n,
        ps,
        {"u": MOST},
        {"start": [none("usize", "$u"), "_0 = (const usize::MAX, move $u)", "return"]},
    )
hint(
    "Successors",
    "Out, F",
    {"u": MOST, "d": "isize"},
    {
        "start": [
            f"$d = discriminant({field(0,OUT)})",
            "switchInt(move $d) -> [1: @some, otherwise: @over]",
        ],
        "some": [none("usize", "$u"), "_0 = (const 1_usize, move $u)", "return"],
        "over": NOTHING,
    },
)
hint(
    "StepBy",
    "I",
    {
        **HINTS,
        "u": MOST,
        "d": "isize",
        "n": "usize",
        "m": "usize",
        "l": "usize",
        "b": "bool",
        "q": "usize",
    },
    {
        "head": [f"$n = Add(copy {field(1)}, const 1_usize)"] + inner(field(0, "I"), "which"),
        "which": [
            "$l = copy " + LOWER,
            "$b = copy " + field(2, "bool"),
            f"$d = discriminant({UPPER})",
            "switchInt(copy $b) -> [0: @later, otherwise: @first]",
        ],
        "first": [
            "$q = copy $l",
            "switchInt(copy $q) -> [0: @first_most, otherwise: @first_least]",
        ],
        "first_least": [
            "$l = Sub(copy $l, const 1_usize)",
            "$l = Div(copy $l, copy $n)",
            "$l = Add(copy $l, const 1_usize)",
            "goto -> @first_most",
        ],
        "first_most": ["switchInt(copy $d) -> [1: @first_some, otherwise: @none]"],
        "first_some": [
            f"$m = {at_most(UPPER)}",
            "switchInt(copy $m) -> [0: @there, otherwise: @first_there]",
        ],
        "first_there": [
            "$m = Sub(copy $m, const 1_usize)",
            "$m = Div(copy $m, copy $n)",
            "$m = Add(copy $m, const 1_usize)",
            "goto -> @there",
        ],
        "later": [
            "$l = Div(copy $l, copy $n)",
            "switchInt(copy $d) -> [1: @later_some, otherwise: @none]",
        ],
        "later_some": [f"$m = {at_most(UPPER)}", "$m = Div(copy $m, copy $n)", "goto -> @there"],
        "there": [some("copy $m", "usize", "$u"), "goto -> @end"],
        "none": [none("usize", "$u"), "goto -> @end"],
        "end": ["_0 = (copy $l, move $u)", "return"],
    },
)

# One that is only lent, which is asked itself.
body(
    "size_hint_lent",
    ["&&mut I"],
    HINT,
    {"r": "&I"},
    {
        "head": ["$r = &(*(*_1))", "_0 = <I as Iterator>::size_hint(move $r) " + to("end")],
        "end": ["return"],
    },
)
for kind in ("option", "result", "flow"):
    ty, n, name, stop, on = trying(kind, "B")
    body(
        f"try_fold_{kind}",
        ["&mut I", "B", "F"],
        ty,
        {**ASKS, **CALLS, "m": "B", "a": "(B, Item)", "v": ty, "e": "isize"},
        {
            "start": ["$m = move _2", "goto -> @head"],
            **ask(NEXT, "(*_1)", "item", "done", "head"),
            "item": call("_3", ["move $m", "move " + got("o")], ["B", "Item"], "told"),
            "told": [
                "$e = discriminant($v)",
                f"switchInt(move $e) -> [{n}: @next, otherwise: @stop]",
            ],
            "next": [f"$m = move (($v as {name}).0: B)"]
            + dead("g", "a", "v", "e", "o", "d")
            + ["goto -> @head"],
            "stop": stop("$v") + ["goto -> @end"],
            "done": [on("move $m", "_0"), "goto -> @end"],
            "end": ["drop(_3) " + to("gone")],
            "gone": ["return"],
        },
    )
    ty, n, name, stop, on = trying(kind, UNIT)
    body(
        f"try_for_each_{kind}",
        ["&mut I", "F"],
        ty,
        {**ASKS, **CALLS, "a": "(Item,)", "v": ty, "e": "isize", "u": UNIT},
        {
            **ask(NEXT, "(*_1)", "item", "done", "head"),
            "item": call("_2", ["move " + got("o")], ["Item"], "told"),
            "told": [
                "$e = discriminant($v)",
                f"switchInt(move $e) -> [{n}: @next, otherwise: @stop]",
            ],
            "next": dead("g", "a", "v", "e", "o", "d") + ["goto -> @head"],
            "stop": stop("$v") + ["goto -> @end"],
            "done": ["$u = ()", on("move $u", "_0"), "goto -> @end"],
            "end": ["drop(_2) " + to("gone")],
            "gone": ["return"],
        },
    )

# From behind.
body(
    "rfold",
    ["I", "B", "F"],
    "B",
    {**ASKS, **CALLS, "a": "(B, Item)"},
    {
        **ask(BACK, "_1", "item", "done", "head"),
        "item": call("_3", ["move _2", "move " + got("o")], ["B", "Item"], "next", "_2"),
        "next": dead("g", "a", "o", "d") + ["goto -> @head"],
        "done": ["_0 = move _2", "drop(_3) " + to("dropped")],
        "dropped": ["drop(_1) " + to("gone")],
        "gone": ["return"],
    },
)
body(
    "rfind",
    ["&mut I", "F"],
    opt("Item"),
    {**ASKS, **CALLS, "p": "&Item", "a": "(&Item,)", "v": "bool"},
    {
        **ask(BACK, "(*_1)", "item", "none", "head"),
        "item": ["$p = &" + got("o")] + call("_2", ["move $p"], ["&Item"], "told"),
        "told": dead("g", "p", "a") + ["switchInt(move $v) -> [0: @other, otherwise: @found]"],
        "other": [f'drop({got("o")}) ' + to("next")],
        "next": dead("v", "o", "d") + ["goto -> @head"],
        "found": [some("move " + got("o"), "Item"), "goto -> @end"],
        "none": [none("Item"), "goto -> @end"],
        "end": ["drop(_2) " + to("gone")],
        "gone": ["return"],
    },
)

# Into a `Vec`, whose items are what is behind these, or are in them.
for name, item, x in (
    ("extend", "Item", "move " + ITEM),
    ("extend_behind", "Out", "copy (*" + got("o") + ")"),
):
    all_ = vec(item)
    body(
        name,
        [f"&mut {all_}", "U"],
        UNIT,
        {**ASKS, "j": "I", "w": f"&mut {all_}", "u": UNIT},
        {
            "start": ["$j = <U as IntoIterator>::into_iter(move _2) " + to("head")],
            **ask(NEXT, "$j", "item", "end", "head"),
            "item": push("(*_1)", x, "next", item),
            "next": dead("w", "u", "o", "d") + ["goto -> @head"],
            "end": ["drop($j) " + to("gone")],
            "gone": ["_0 = ()", "return"],
        },
    )
body(
    "partition",
    ["I", "F"],
    vecs("Item", "Item"),
    {
        **ASKS,
        **CALLS,
        "x": VI,
        "y": VI,
        "p": "&Item",
        "a": "(&Item,)",
        "v": "bool",
        "w": f"&mut {VI}",
        "u": UNIT,
    },
    {
        "start": ["$x = Vec::<Item>::new() " + to("second")],
        "second": ["$y = Vec::<Item>::new() " + to("head")],
        **ask(NEXT, "_1", "item", "done", "head"),
        "item": ["$p = &" + got("o")] + call("_2", ["move $p"], ["&Item"], "told"),
        "told": dead("g", "p", "a") + ["switchInt(move $v) -> [0: @right, otherwise: @left]"],
        "left": push("$x", "move " + ITEM, "next"),
        "right": push("$y", "move " + ITEM, "next"),
        "next": dead("w", "u", "v", "o", "d") + ["goto -> @head"],
        "done": ["_0 = (move $x, move $y)", "drop(_2) " + to("dropped")],
        "dropped": ["drop(_1) " + to("gone")],
        "gone": ["return"],
    },
)
pair = got("o", "(A, B)")
body(
    "unzip",
    ["I"],
    vecs("A", "B"),
    {
        **ASKS,
        "x": "std::vec::Vec<A>",
        "y": "std::vec::Vec<B>",
        "q": "A",
        "w": "&mut std::vec::Vec<A>",
        "z": "&mut std::vec::Vec<B>",
        "u": UNIT,
    },
    {
        "start": ["$x = Vec::<A>::new() " + to("second")],
        "second": ["$y = Vec::<B>::new() " + to("head")],
        **ask(NEXT, "_1", "item", "done", "head"),
        "item": push("$x", f"move ({pair}.0: A)", "other", "A"),
        "other": [
            "$z = &mut $y",
            f"$u = Vec::<B>::push(move $z, move ({pair}.1: B)) " + to("next"),
        ],
        "next": dead("w", "z", "u", "o", "d") + ["goto -> @head"],
        "done": ["_0 = (move $x, move $y)", "drop(_1) " + to("gone")],
        "gone": ["return"],
    },
)
VB = vec("B")
for kind in ("option", "result"):
    item, n, name, _, _ = trying(kind, "B")
    ty, _, _, stop, on = trying(kind, VB)
    body(
        f"collect_{kind}",
        ["I"],
        ty,
        {**ASKS, "x": VB, "e": "isize", "w": f"&mut {VB}", "u": UNIT},
        {
            "start": ["$x = Vec::<B>::new() " + to("head")],
            **ask(NEXT, "_1", "item", "done", "head"),
            "item": [
                f'$e = discriminant({got("o")})',
                f"switchInt(move $e) -> [{n}: @good, otherwise: @stop]",
            ],
            "good": push("$x", f'move (({got("o")} as {name}).0: B)', "next", "B"),
            "next": dead("w", "u", "e", "o", "d") + ["goto -> @head"],
            "stop": stop(got("o")) + ["drop($x) " + to("end")],
            "done": [on("move $x", "_0"), "goto -> @end"],
            "end": ["drop(_1) " + to("gone")],
            "gone": ["return"],
        },
    )
for name, put, x in (
    ("collect_chars", "push", "copy " + got("o")),
    ("collect_chars_behind", "push", "copy (*" + got("o") + ")"),
    ("collect_texts", "push_str", "copy " + got("o")),
):
    body(
        name,
        ["I"],
        STR,
        {**ASKS, "w": f"&mut {STR}", "u": UNIT},
        {
            "start": ["_0 = std::string::String::new() " + to("head")],
            **ask(NEXT, "_1", "item", "end", "head"),
            "item": [
                "$w = &mut _0",
                f"$u = std::string::String::{put}(move $w, {x}) " + to("next"),
            ],
            "next": dead("w", "u", "o", "d") + ["goto -> @head"],
            "end": ["drop(_1) " + to("gone")],
            "gone": ["return"],
        },
    )

# Two at once.
Q = got("q", "Other")
body(
    "eq",
    ["I", "U"],
    "bool",
    {**ASKS, "j": "J", "s": "&mut J", "q": opt("Other"), "p": "&Item", "t": "&Other", "v": "bool"},
    {
        "start": ["$j = <U as IntoIterator>::into_iter(move _2) " + to("head")],
        **ask(NEXT, "_1", "item", "over", "head"),
        **ask(NEXT, "$j", "both", "longer", "item", o="q", r="s", I="J"),
        "both": [
            "$p = &" + got("o"),
            "$t = &" + Q,
            "$v = <Item as PartialEq<Other>>::eq(move $p, move $t) " + to("told"),
        ],
        "told": [f"drop({Q}) " + to("one_gone")],
        "one_gone": [f'drop({got("o")}) ' + to("both_gone")],
        "both_gone": ["switchInt(copy $v) -> [0: @unequal, otherwise: @next]"],
        "next": dead("p", "t", "v", "q", "o", "d") + ["goto -> @head"],
        "longer": [f'drop({got("o")}) ' + to("unequal")],
        **ask(NEXT, "$j", "shorter", "equal", "over", o="q", r="s", I="J"),
        "shorter": [f"drop({Q}) " + to("unequal")],
        "equal": ["_0 = const true", "goto -> @end"],
        "unequal": ["_0 = const false", "goto -> @end"],
        "end": ["drop($j) " + to("dropped")],
        "dropped": ["drop(_1) " + to("gone")],
        "gone": ["return"],
    },
)
body(
    "is_sorted",
    ["I"],
    "bool",
    {**ASKS, "m": "Item", "x": "&Item", "y": "&Item", "v": "bool"},
    {
        **ask(NEXT, "_1", "one", "yes", "start"),
        "one": ["$m = move " + got("o")] + dead("o", "d") + ["goto -> @head"],
        **ask(NEXT, "_1", "item", "done", "head"),
        "item": [
            "$x = &$m",
            "$y = &" + got("o"),
            "$v = <Item as PartialOrd>::le(move $x, move $y) " + to("told"),
        ],
        "told": dead("x", "y") + ["switchInt(move $v) -> [0: @no, otherwise: @let_go]"],
        "let_go": ["drop($m) " + to("new")],
        "new": ["$m = move " + got("o")] + dead("v", "o", "d") + ["goto -> @head"],
        "no": ["_0 = const false", "drop(" + got("o") + ") " + to("last")],
        "done": ["_0 = const true", "goto -> @last"],
        "last": ["drop($m) " + to("end")],
        "yes": ["_0 = const true", "goto -> @end"],
        "end": ["drop(_1) " + to("gone")],
        "gone": ["return"],
    },
)

# `==` of what is made of another type, where somebody wrote what it means for that one.
both = [f"&{opt('Item')}"] * 2
body(
    "Option::eq",
    both,
    "bool",
    {"d": "isize", "e": "isize", "b": "bool", "x": "&Item", "y": "&Item"},
    {
        "start": [
            "$d = discriminant((*_1))",
            "$e = discriminant((*_2))",
            "$b = Eq(copy $d, copy $e)",
            "switchInt(move $b) -> [0: @other, otherwise: @same]",
        ],
        "other": ["_0 = const false", "return"],
        "same": ["switchInt(copy $d) -> [1: @some, otherwise: @none]"],
        "none": ["_0 = const true", "return"],
        "some": [
            "$x = &(((*_1) as Some).0: Item)",
            "$y = &(((*_2) as Some).0: Item)",
            "_0 = <Item as PartialEq>::eq(copy $x, copy $y) " + to("end"),
        ],
        "end": ["return"],
    },
)
body(
    "Option::ne",
    both,
    "bool",
    {"b": "bool"},
    {
        "start": [f"$b = <{opt('Item')} as PartialEq>::eq(copy _1, copy _2) " + to("told")],
        "told": ["_0 = Not(move $b)", "return"],
    },
)
for method in "eq", "ne":
    body(
        f"Box::{method}",
        ["&std::boxed::Box<Item>"] * 2,
        "bool",
        {"x": "&Item", "y": "&Item"},
        {
            "start": [
                "$x = &(*(*_1))",
                "$y = &(*(*_2))",
                f"_0 = <Item as PartialEq>::{method}(copy $x, copy $y) " + to("end"),
            ],
            "end": ["return"],
        },
    )

# `retain` of what has a destructor. It is not said whether that runs before the next one is asked
# about, or after all of them, so where that can be noticed (`_or_later`) it is either. `taken_out`
# is `remove` for one that is asked about every element anyway, and moves each once for all that go.
for suffix, lent, by in ("", "&", "Index"), ("_mut", "&mut ", "IndexMut"):
    for either in "", "_or_later":
        one = f"<{VI} as {by}<usize>>::{by.lower().replace('xm', 'x_m')}"
        drops = ["drop($o) " + to("head")]
        body(
            f"retain{suffix}{either}",
            [f"&mut {VI}", "F"],
            UNIT,
            {
                **CALLS,
                "i": "usize",
                "n": "usize",
                "b": "bool",
                "l": "usize",
                "q": VI,
                "w": f"&{VI}",
                "m": f"{lent}{VI}",
                "z": f"&mut {VI}",
                "p": f"{lent}Item",
                "a": f"({lent}Item,)",
                "v": "bool",
                "o": "Item",
                "u": UNIT,
            },
            {
                "start": ["$i = const 0_usize"]
                + (["$l = up_to(const 1_usize) " + to("later")] if either else ["goto -> @head"]),
                **({"later": [f"$q = Vec::<Item>::new() {to('head')}"]} if either else {}),
                "head": ["$w = &(*_1)", f"$n = Vec::<Item>::len(copy $w) {to('seen')}"],
                "seen": [
                    "$b = Lt(copy $i, copy $n)",
                    "switchInt(move $b) -> [0: @done, otherwise: @item]",
                ],
                "item": [f"$m = {lent}(*_1)", f"$p = {one}(move $m, copy $i) {to('ask')}"],
                "ask": call("_2", ["move $p"], [f"{lent}Item"], "told"),
                "told": dead("g", "a", "p", "m")
                + ["switchInt(move $v) -> [0: @gone, otherwise: @stays]"],
                "stays": ["$i = Add(copy $i, const 1_usize)", "goto -> @head"],
                "gone": [
                    "$z = &mut (*_1)",
                    f"$o = Vec::<Item>::taken_out(move $z, copy $i) {to('taken')}",
                ],
                **(
                    {
                        "taken": ["switchInt(copy $l) -> [0: @now, otherwise: @keep]"],
                        "now": drops,
                        "keep": ["$z = &mut $q", f"$u = Vec::<Item>::push(move $z, move $o) {to('head')}"],
                        "done": ["drop($q) " + to("let_go")],
                    }
                    if either
                    else {"taken": drops, "done": ["goto -> @let_go"]}
                ),
                "let_go": ["drop(_2) " + to("end")],
                "end": ["_0 = ()", "return"],
            },
        )

# Numbers without an end, of which there is none after the last.
adapter(
    "RangeFrom",
    "Out",
    "next",
    OUT,
    {"n": "Out", "m": "Out"},
    {
        "head": [
            "$n = copy " + field(0, "Out"),
            "$m = <Out as std::iter::Step>::forward(copy $n, const 1_usize) " + to("one"),
        ],
        "one": [field(0, "Out") + " = move $m", some("move $n", "Out"), "return"],
    },
)
adapter(
    "RangeFrom",
    "Out",
    "nth",
    OUT,
    {"n": "Out", "m": "Out"},
    {
        "head": [
            "$n = <Out as std::iter::Step>::forward(copy "
            + field(0, "Out")
            + ", copy _2) "
            + to("there")
        ],
        "there": ["$m = <Out as std::iter::Step>::forward(copy $n, const 1_usize) " + to("one")],
        "one": [field(0, "Out") + " = move $m", some("move $n", "Out"), "return"],
    },
    ["usize"],
)
hint(
    "RangeFrom",
    "Out",
    {"u": MOST},
    {"start": [none("usize", "$u"), "_0 = (const usize::MAX, move $u)", "return"]},
)

# What asks how many there are whenever there is no room.
for name, item, x in (
    ("extend_asked", "Item", "move " + ITEM),
    ("extend_behind_asked", "Out", "copy (*" + got("o") + ")"),
):
    all_ = vec(item)
    body(
        name,
        [f"&mut {all_}", "U"],
        UNIT,
        {
            **ASKS,
            "j": "I",
            "h": HINT,
            "c": "&I",
            "n": "usize",
            "v": f"&mut {all_}",
            "w": f"&{all_}",
            "l": "usize",
            "m": "usize",
            "b": "bool",
            "u": UNIT,
        },
        {
            "start": ["$j = <U as IntoIterator>::into_iter(move _2) " + to("head")],
            **ask(NEXT, "$j", "item", "end", "head"),
            "item": ["$w = &(*_1)", f"$l = Vec::<{item}>::len(copy $w) " + to("some")],
            "some": [f"$m = Vec::<{item}>::capacity(copy $w) " + to("full")],
            "full": [
                "$b = Eq(copy $l, copy $m)",
                "switchInt(move $b) -> [0: @push, otherwise: @grow]",
            ],
            "grow": ["$c = &$j", "$h = <I as Iterator>::size_hint(copy $c) " + to("grown")],
            "grown": ["$n = " + SAT % ("add", "copy " + LOWER, "const 1_usize") + to("reserve")],
            "reserve": [
                "$v = &mut (*_1)",
                f"$u = Vec::<{item}>::reserve(move $v, copy $n) " + to("push"),
            ],
            "push": ["$v = &mut (*_1)", f"$u = Vec::<{item}>::push(move $v, {x}) " + to("pushed")],
            "pushed": dead("v", "w", "c", "h", "n", "m", "l", "b", "u", "o", "d")
            + ["goto -> @head"],
            "end": ["drop($j) " + to("gone")],
            "gone": ["_0 = ()", "return"],
        },
    )

text = "\n".join(out)
assert "$" not in text and "@" not in text
print(text.rstrip("\n"))
