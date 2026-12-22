//! Replay rendering and target selection.

use crate::mir::parse;
use crate::mir::verify::artifacts::{
    build_script_cfgs, newest_artifact, select_artifacts, target_directory_from_metadata,
};
use crate::mir::verify::manifest::{
    dependency_names, dependency_packages, nearest_manifest, profile_settings,
};
use crate::mir::verify::options::{Profile, crate_options_at, crate_options_with};
use crate::mir::verify::replay::render_arg;
use std::path::Path;

#[test]
fn render_arg_types_a_counterexample_value() {
    use parse::Ty;
    assert_eq!(render_arg("b", &Ty::Bool, "0").unwrap(), "false");
    assert_eq!(render_arg("b", &Ty::Bool, "1").unwrap(), "true");
    assert_eq!(render_arg("x", &Ty::I8, "255").unwrap(), "-1");
    assert_eq!(render_arg("x", &Ty::I8, "128").unwrap(), "-128");
    assert_eq!(render_arg("x", &Ty::U8, "255").unwrap(), "255");
    assert_eq!(render_arg("x", &Ty::I8, "127").unwrap(), "127");
    assert!(render_arg("x", &Ty::Other("S".into()), "0").is_err());
}

#[test]
fn dependency_names_reads_dotted_and_quoted_keys() {
    let toml = "[dependencies]\ndep.path = \"../dep\"\nfoo = \"1\"\n\n                    [dependencies.\"bar\"]\nversion = \"1\"\n";
    let names = dependency_names(toml);
    assert!(names.contains(&"dep".to_string()), "dotted key -> `dep`, got {names:?}");
    assert!(names.contains(&"foo".to_string()), "got {names:?}");
    assert!(names.contains(&"bar".to_string()), "quoted sub-table, got {names:?}");
    assert!(
        !names.iter().any(|n| n.contains('.') || n.contains('"')),
        "no dots or quotes may survive, got {names:?}"
    );
}

/// A caller-supplied search directory must survive every path out of
/// `crate_options_with`, including the ones that find no manifest and probe no
/// externs: the CLI adds the directories to the final invocation itself, so a
/// library caller that trusted the returned options would silently lose them.
#[test]
fn crate_options_with_keeps_supplied_search_paths_without_a_manifest() {
    let loose = std::path::Path::new("/nonexistent/verif-no-manifest/lib.rs");
    let dir = std::path::PathBuf::from("/tmp/verif-supplied-deps");
    let opts = crate_options_with(loose, std::slice::from_ref(&dir));
    assert_eq!(opts.search_paths, vec![dir]);
}

/// A renamed dependency's rlib is named after the *package*, not the manifest key:
/// The same must hold on the branch where the manifest *has* dependencies and the
/// target directory exists, but no artifact matches -- the case a CLI test cannot
/// see, because the CLI re-adds the directories itself.
#[test]
fn crate_options_with_keeps_supplied_search_paths_without_artifacts() {
    let root = std::env::temp_dir().join(format!("verif-noartifact-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("create src");
    std::fs::create_dir_all(root.join("target").join("debug").join("deps"))
        .expect("create target/debug/deps");
    std::fs::write(root.join("src").join("lib.rs"), "").expect("write lib.rs");
    std::fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"noartifact\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n\
             [dependencies]\ndep = \"1\"\n",
    )
    .expect("write manifest");
    let dir = root.join("supplied");
    let opts = crate_options_at(
        &root.join("src").join("lib.rs"),
        std::slice::from_ref(&dir),
        Profile::Debug,
        Some(&root.join("target")),
    );
    assert_eq!(opts.search_paths, vec![dir], "no artifact is not 'no directories'");
    let _ = std::fs::remove_dir_all(&root);
}

/// The preferred profile's directory decides, and the other profile is the
/// fallback -- so a fresh release build is not masked by a stale debug artifact
/// (nor the reverse, which is the defect the previous order had).
#[test]
fn select_artifacts_prefers_the_first_directory_with_a_match() {
    let root = std::env::temp_dir().join(format!("verif-select-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let dbg = root.join("debug").join("deps");
    let rel = root.join("release").join("deps");
    std::fs::create_dir_all(&dbg).expect("create debug/deps");
    std::fs::create_dir_all(&rel).expect("create release/deps");
    let d = dbg.join("libdep-dbg.rlib");
    let r = rel.join("libdep-rel.rlib");
    std::fs::write(&d, b"").expect("write debug");
    std::fs::write(&r, b"").expect("write release");
    // Make the debug artifact the *newer* one, so a timestamp rule and the
    // directory rule disagree and the assertion pins the directory rule.
    let later = std::time::SystemTime::now() + std::time::Duration::from_secs(60);
    if let Ok(f) = std::fs::File::options().write(true).open(&d) {
        let _ = f.set_modified(later);
    }
    let deps = vec![("dep".to_string(), "dep".to_string())];
    let got = select_artifacts(&[dbg.clone(), rel.clone()], &deps);
    assert_eq!(got, vec![("dep".to_string(), d.clone())]);
    let got = select_artifacts(&[rel.clone(), dbg.clone()], &deps);
    assert_eq!(got, vec![("dep".to_string(), r.clone())]);
    let _ = std::fs::remove_dir_all(&root);
}

/// Within one directory the newest artifact wins; the *directory* order is the
/// caller's, so a profile cannot shadow another by timestamp.
#[test]
fn newest_artifact_picks_the_newest_in_one_directory() {
    let dir = std::env::temp_dir().join(format!("verif-newest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create dir");
    let old = dir.join("libdep-aaa.rlib");
    let new = dir.join("libdep-bbb.rlib");
    std::fs::write(&old, b"").expect("write old");
    std::fs::write(&new, b"").expect("write new");
    let later = std::time::SystemTime::now() + std::time::Duration::from_secs(60);
    if let Ok(f) = std::fs::File::options().write(true).open(&new) {
        let _ = f.set_modified(later);
    }
    let got = newest_artifact(&dir, "libdep-").map(|(p, _)| p);
    assert_eq!(got.as_deref(), Some(new.as_path()));
    assert!(newest_artifact(&dir, "libother-").is_none());
    let _ = std::fs::remove_dir_all(&dir);
}

/// Cargo's defaults are on/on for `dev` and off/off for `release`; a manifest may
/// override either one, from the workspace root, per package, or per package
/// *version* -- and the package named is the one being verified, never the root's.
///
/// The fixtures are real Cargo layouts: a member is *listed* in `[workspace]
/// members`, because Cargo rejects a crate that sits inside a workspace directory
/// without being one, and a layout Cargo rejects cannot show that verification
/// agrees with a Cargo build.
/// Cargo must accept the fixture, *and* resolve it to the workspace the assertion
/// is about.
///
/// Checking only that `cargo metadata` succeeds and lists the package is not
/// enough: a crate Cargo treats as **standalone** also lists itself, so the same
/// check passes for both outcomes and cannot tell them apart. `workspace_root` is
/// the field that separates them, so it is asserted explicitly.
#[cfg(feature = "std")]
fn assert_cargo_workspace(manifest: &Path, expected_root: &Path, expect: &[&str]) {
    let Ok(out) = std::process::Command::new("cargo")
        .args(["metadata", "--no-deps", "--offline", "--format-version", "1"])
        .arg("--manifest-path")
        .arg(manifest)
        .output()
    else {
        eprintln!("verif: no `cargo` on PATH; the fixture's validity is unchecked");
        return;
    };
    assert!(
        out.status.success(),
        "Cargo rejects the fixture layout:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json = String::from_utf8_lossy(&out.stdout);
    let field = "\"workspace_root\":\"";
    let at = json.find(field).expect("metadata carries `workspace_root`");
    let rest = &json[at + field.len()..];
    // The value is JSON-escaped: on Windows a separator arrives as `\\`, so the
    // raw slice never equals a `Path` and a valid workspace would "fail".
    let raw = &rest[..rest.find('"').expect("a closing quote")];
    let unescaped = json_unescape(raw);
    let reported = Path::new(&unescaped);
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    assert_eq!(
        canon(reported),
        canon(expected_root),
        "Cargo resolves the fixture to a different workspace"
    );
    for name in expect {
        assert!(
            json.contains(&format!("\"name\":\"{name}\"")),
            "Cargo's metadata does not list `{name}`"
        );
    }
}

/// A JSON string's escapes, undone: `\\` -> `\`, `\"` -> `"`, `\/` -> `/`, and
/// `\uXXXX`. A path is all a `workspace_root` value can be, so the other escapes
/// only need to survive.
#[cfg(feature = "std")]
fn json_unescape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut it = s.chars();
    while let Some(c) = it.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match it.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('r') => out.push('\r'),
            Some('u') => {
                let hex: String = it.by_ref().take(4).collect();
                if let Some(ch) = u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32) {
                    out.push(ch);
                }
            }
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}

/// A JSON-escaped Windows path must come back as the path it spells.
#[test]
fn a_json_escaped_path_is_unescaped_before_it_is_compared() {
    assert_eq!(json_unescape("C:\\\\repo\\\\tools\\\\oracle"), r"C:\repo\tools\oracle");
    assert_eq!(json_unescape("/tmp/plain"), "/tmp/plain");
}

/// Cargo honours an exclusion that spells the path the caller used, *through a
/// symlink* -- so the manifest path must stay lexical. Canonicalising it resolved
/// the link, the entry stopped matching, and the crate was verified as a member
/// under the workspace profile instead of standalone.
#[cfg(unix)]
#[test]
fn a_symlinked_manifest_path_still_matches_an_absolute_exclusion() {
    let root = std::env::temp_dir().join(format!("verif-symlink-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("real").join("tools").join("oracle").join("src"))
        .expect("create crate");
    std::fs::write(root.join("real").join("tools").join("oracle").join("src").join("lib.rs"), "")
        .expect("write lib");
    let real = root.join("real");
    let manifest = real.join("tools").join("oracle").join("Cargo.toml");
    let text = "[package]\nname = \"oracle\"\n";
    std::fs::write(&manifest, text).expect("write crate manifest");
    std::os::unix::fs::symlink(&real, root.join("link")).expect("create symlink");
    let linked = root.join("link").join("tools").join("oracle").join("Cargo.toml");
    std::fs::write(
        real.join("Cargo.toml"),
        format!(
            "[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"{}\"]\n\n\
                 [profile.dev]\noverflow-checks = false\n",
            root.join("link").join("tools").join("oracle").display()
        ),
    )
    .expect("write workspace manifest");
    // Cargo's own answer for the symlinked manifest path.
    assert_cargo_workspace(
        &linked,
        root.join("link").join("tools").join("oracle").as_path(),
        &["oracle"],
    );
    // Through the front door: the CLI finds the manifest from the *source file*,
    // so this is where a canonicalising `nearest_manifest` broke the comparison.
    let source = root.join("link").join("tools").join("oracle").join("src").join("lib.rs");
    let found = nearest_manifest(&source).expect("a manifest above the source");
    assert_eq!(
        found, linked,
        "the manifest keeps the spelling the caller used, not a canonical one"
    );
    assert_eq!(
        profile_settings(text, &found, Profile::Debug),
        (true, true),
        "an exclusion spelled the way the caller spelled the path still excludes"
    );
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn profile_settings_follow_cargo_defaults_and_overrides() {
    let root = std::env::temp_dir().join(format!("verif-profiles-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    // A standalone crate: no workspace above it at all.
    let solo = std::env::temp_dir().join(format!("verif-solo-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&solo);
    std::fs::create_dir_all(solo.join("src")).expect("create solo");
    std::fs::write(solo.join("src").join("lib.rs"), "").expect("write lib");
    let solo_manifest = solo.join("Cargo.toml");
    std::fs::write(&solo_manifest, "[package]\nname = \"c\"\n").expect("write manifest");
    let text = "[package]\nname = \"c\"\n";
    assert_eq!(profile_settings(text, &solo_manifest, Profile::Debug), (true, true));
    assert_eq!(profile_settings(text, &solo_manifest, Profile::Release), (false, false));
    // One override, in the crate's own manifest, leaves the other at its default.
    let own = "[package]\nname = \"c\"\n\n[profile.release]\noverflow-checks = true\n";
    std::fs::write(&solo_manifest, own).expect("write manifest");
    assert_eq!(profile_settings(own, &solo_manifest, Profile::Release), (true, false));
    let _ = std::fs::remove_dir_all(&solo);
    // A workspace with one member, which is a real Cargo layout.
    std::fs::create_dir_all(root.join("crate").join("src")).expect("create member");
    std::fs::write(root.join("crate").join("src").join("lib.rs"), "").expect("write lib");
    let ws = root.join("Cargo.toml");
    let member = root.join("crate").join("Cargo.toml");
    std::fs::write(&ws, "[workspace]\nmembers = [\"crate\"]\n").expect("write workspace");
    let worker = "[package]\nname = \"worker\"\nversion = \"1.2.3\"\n";
    std::fs::write(&member, worker).expect("write member manifest");
    // A workspace member's profile table is the *root's*: Cargo ignores the
    // member's own, so verification must too.
    std::fs::write(
        &ws,
        "[workspace]\nmembers = [\"crate\"]\n\n[profile.release]\ndebug-assertions = true\n",
    )
    .expect("write workspace");
    // Cargo *warns* that a member's own profile table is ignored -- it does not
    // reject the file, which is why this is the spelling that can show the rule.
    let own_table = format!("{worker}\n[profile.release]\noverflow-checks = true\n");
    std::fs::write(&member, &own_table).expect("write member manifest");
    assert_cargo_workspace(&member, &root, &["worker"]);
    assert_eq!(
        profile_settings(&own_table, &member, Profile::Release),
        (false, true),
        "the root's `debug-assertions` applies; the member's own table is ignored"
    );
    // A *package* override is applied ahead of the workspace-wide value, and it is
    // selected by the *verified* package's name -- a root package's override must
    // not be applied to every member.
    std::fs::write(
        &ws,
        "[package]\nname = \"app\"\n\n[workspace]\nmembers = [\"crate\"]\n\n\
         [profile.dev]\noverflow-checks = false\n\n\
         [profile.dev.package.app]\ndebug-assertions = false\n\n\
         [profile.dev.package.worker]\noverflow-checks = true\ndebug-assertions = true\n",
    )
    .expect("write workspace");
    assert_eq!(
        profile_settings(worker, &member, Profile::Debug),
        (true, true),
        "the member's own override wins, not the root package's"
    );
    // The version-qualified spellings select too: `name:1.2.3` in the profile
    // table, `name@1.2.3` as a package ID.
    for selector in ["worker:1.2.3", "worker@1.2.3"] {
        std::fs::write(
            &ws,
            format!(
                "[workspace]\nmembers = [\"crate\"]\n\n[profile.dev]\noverflow-checks = false\n\n\
                 [profile.dev.package.\"{selector}\"]\noverflow-checks = true\n"
            ),
        )
        .expect("write workspace");
        assert_eq!(
            profile_settings(worker, &member, Profile::Debug),
            (true, true),
            "the selector `{selector}` must apply"
        );
    }
    // ...including when the member *inherits* its version from the workspace.
    let inherited_version = "[package]\nname = \"worker\"\nversion.workspace = true\n";
    std::fs::write(&member, inherited_version).expect("write member manifest");
    std::fs::write(
        &ws,
        "[workspace]\nmembers = [\"crate\"]\n\n[workspace.package]\nversion = \"1.2.3\"\n\n\
         [profile.dev]\noverflow-checks = false\n\n\
         [profile.dev.package.\"worker:1.2.3\"]\noverflow-checks = true\n",
    )
    .expect("write workspace");
    assert_eq!(
        profile_settings(inherited_version, &member, Profile::Debug),
        (true, true),
        "an inherited version resolves the selector"
    );
    // ...and the `"*"` wildcard configures *dependencies*, so it must not reach
    // the member being verified.
    std::fs::write(
        &ws,
        "[workspace]\nmembers = [\"crate\"]\n\n[profile.dev]\noverflow-checks = false\n\n\
         [profile.dev.package.\"*\"]\ndebug-assertions = false\n",
    )
    .expect("write workspace");
    std::fs::write(&member, worker).expect("write member manifest");
    assert_eq!(
        profile_settings(worker, &member, Profile::Debug),
        (false, true),
        "the dependency wildcard does not apply to a workspace member"
    );
    let _ = std::fs::remove_dir_all(&root);
}

/// The reported shape, exactly: a globbed member and an absolute `exclude` whose
/// *relative* spelling is the member's directory. Cargo includes the crate (the
/// absolute entry names `/crates/tools`, not the workspace's `crates/tools`), so
/// verification must read the workspace's release profile -- `overflow-checks`
/// on -- and not the standalone default.
#[test]
fn an_absolute_exclusion_does_not_remove_a_globbed_member() {
    let root = std::env::temp_dir().join(format!("verif-abs-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("crates").join("tools").join("src")).expect("create crate");
    std::fs::write(root.join("crates").join("tools").join("src").join("lib.rs"), "")
        .expect("write lib");
    let manifest = root.join("crates").join("tools").join("Cargo.toml");
    let text = "[package]\nname = \"tools\"\n";
    std::fs::write(&manifest, text).expect("write crate manifest");
    std::fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"/crates/tools\"]\n\n\
             [profile.release]\noverflow-checks = true\n",
    )
    .expect("write workspace manifest");
    assert_cargo_workspace(&manifest, &root, &["tools"]);
    assert_eq!(
        profile_settings(text, &manifest, Profile::Release),
        (true, false),
        "an absolute exclusion naming another directory leaves the member in the workspace"
    );
    let _ = std::fs::remove_dir_all(&root);
}

/// A crate the workspace *excludes* is built standalone, so its own profile table
/// is the one Cargo uses -- and Cargo's membership rules are read from the
/// `[workspace]` table only, compared as paths.
///
/// Every case is a layout Cargo *accepts*, and every case is cross-checked against
/// Cargo's own answer (`workspace_root` from `cargo metadata`): a case whose layout
/// Cargo rejects, or whose expectation Cargo contradicts, would be asserting
/// something about a build that does not exist. The measured answers are why the
/// `..` case expects a *member* -- Cargo does not collapse `..` in an entry.
#[test]
fn an_excluded_crate_uses_its_own_profile() {
    let root = std::env::temp_dir().join(format!("verif-exclude-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for dir in ["oracle", "b"] {
        std::fs::create_dir_all(root.join("tools").join(dir).join("src")).expect("create crate");
        std::fs::write(root.join("tools").join(dir).join("src").join("lib.rs"), "")
            .expect("write lib");
        // `tools/*` is a glob Cargo expands, so every directory under it must be a
        // crate or Cargo rejects the workspace.
        std::fs::write(
            root.join("tools").join(dir).join("Cargo.toml"),
            format!("[package]\nname = \"{dir}\"\n"),
        )
        .expect("write crate manifest");
    }
    std::fs::create_dir_all(root.join("src")).expect("create root package");
    std::fs::write(root.join("src").join("lib.rs"), "").expect("write root lib");
    let manifest = root.join("tools").join("oracle").join("Cargo.toml");
    let text = "[package]\nname = \"oracle\"\n";
    std::fs::write(&manifest, text).expect("write crate manifest");
    let root_manifest = root.join("Cargo.toml");
    let profile = "\n\n[profile.dev]\noverflow-checks = false\n";
    let dev = Profile::Debug;
    let crate_dir = manifest.parent().expect("crate dir");
    let abs = crate_dir.display();
    // `(workspace table, standalone?)`. `standalone` is Cargo's answer, checked
    // below and then required of `profile_settings`.
    let cases: Vec<(String, bool)> = vec![
        // A literal exclude names the member: standalone.
        (
            format!("[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"tools/oracle\"]{profile}"),
            true,
        ),
        // A *glob* in `exclude` is literal, so it excludes nothing.
        (format!("[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"tools/*\"]{profile}"), false),
        // `.` and a trailing slash are not path components.
        (
            format!(
                "[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"./tools/oracle\"]{profile}"
            ),
            true,
        ),
        (
            format!("[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"tools/oracle/\"]{profile}"),
            true,
        ),
        // `..` *is* a component, and Cargo does not collapse it.
        (
            format!(
                "[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"tools/b/../oracle\"]{profile}"
            ),
            false,
        ),
        // An explicit `members` entry wins over an `exclude` entry.
        (
            format!(
                "[workspace]\nmembers = [\"tools/oracle\"]\nexclude = [\"tools/oracle\"]{profile}"
            ),
            false,
        ),
        // An absolute entry replaces the root, so `/tools/oracle` is not this crate.
        (
            format!("[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"/tools/oracle\"]{profile}"),
            false,
        ),
        // ...and one that spells the real path does exclude it.
        (format!("[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"{abs}\"]{profile}"), true),
        // Several entries on one line are all read.
        (
            format!(
                "[workspace]\nmembers = [\"tools/*\"]\nexclude = [\"tools/b\", \"tools/oracle\"]{profile}"
            ),
            true,
        ),
        // `[package] exclude` is about published files, not membership.
        (
            format!(
                "[package]\nname = \"app\"\nexclude = [\"tools/oracle\"]\n\n\
                     [workspace]\nmembers = [\"tools/*\"]{profile}"
            ),
            false,
        ),
    ];
    for (table, standalone) in cases {
        std::fs::write(&root_manifest, &table).expect("write workspace manifest");
        let expected_root = if standalone { crate_dir } else { root.as_path() };
        assert_cargo_workspace(&manifest, expected_root, &["oracle"]);
        let want = if standalone { (true, true) } else { (false, true) };
        assert_eq!(
            profile_settings(text, &manifest, dev),
            want,
            "verification disagrees with Cargo on this workspace table:\n{table}"
        );
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// A build script's `cfg`s are per profile, so the *preferred* profile's record
/// decides. A record that emits no `cargo:rustc-cfg` is still a record -- inheriting
/// the other profile's flags there would compile a configuration Cargo never built --
/// and only a *missing* record falls back.
#[test]
fn build_script_cfgs_reads_the_preferred_profile() {
    let root = std::env::temp_dir().join(format!("verif-cfgs-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    // Cargo's layout is `build/<pkg>-<hash>/<hash>/output`: the package directory
    // holds one directory per build, and the record lives inside it.
    let rec = |profile: &str, hash: &str, body: &str| {
        let d = root.join(profile).join("build").join(format!("pkg-{hash}")).join("run");
        std::fs::create_dir_all(&d).expect("create build record dir");
        std::fs::write(d.join("output"), body).expect("write build record");
        d.join("output")
    };
    let text = "[package]\nname = \"pkg\"\nversion = \"0.0.0\"\n";
    let dbg = rec("debug", "0123456789abcdef", "cargo:rustc-cfg=debug_only\n");
    let rel = rec("release", "fedcba9876543210", "cargo:rustc-cfg=release_only\n");
    // The debug record is the newer one, so a profile-blind "newest wins" reads it.
    let later = std::time::SystemTime::now() + std::time::Duration::from_secs(60);
    if let Ok(f) = std::fs::File::options().write(true).open(&dbg) {
        let _ = f.set_modified(later);
    }
    assert_eq!(build_script_cfgs(text, &root, Profile::Release), vec!["release_only".to_string()]);
    assert_eq!(build_script_cfgs(text, &root, Profile::Debug), vec!["debug_only".to_string()]);
    // A *flag-free* release record must not inherit the debug flags.
    let _ = std::fs::remove_file(&rel);
    rec("release", "aaaabbbbccccdddd", "cargo:warning=no cfgs here\n");
    assert!(
        build_script_cfgs(text, &root, Profile::Release).is_empty(),
        "a flag-free record is not a missing record"
    );
    // A *neighbouring package* whose name starts with this one (`pkg-sys`) is a
    // different crate: its record must not answer for `pkg`, or its (flag-free)
    // build would erase this package's flags.
    let _ = std::fs::remove_dir_all(root.join("release"));
    rec("release", "fedcba9876543210", "cargo:rustc-cfg=release_only\n");
    let neighbour = root.join("release").join("build").join("pkg-sys-0123456789abcdef");
    std::fs::create_dir_all(neighbour.join("run")).expect("create neighbour dir");
    let nrec = neighbour.join("run").join("output");
    std::fs::write(&nrec, "cargo:rustc-link-lib=z\n").expect("write neighbour record");
    if let Ok(f) = std::fs::File::options().write(true).open(&nrec) {
        let _ = f.set_modified(later); // newer than this package's own record
    }
    assert_eq!(
        build_script_cfgs(text, &root, Profile::Release),
        vec!["release_only".to_string()],
        "a neighbouring package must not answer for this one"
    );
    // ...and only a missing one falls back.
    let _ = std::fs::remove_dir_all(root.join("release"));
    assert_eq!(build_script_cfgs(text, &root, Profile::Release), vec!["debug_only".to_string()]);
    let _ = std::fs::remove_dir_all(&root);
}

/// `foo = { package = "bar" }` links `libbar-*.rlib` as `--extern foo=...`. Reading
/// only the key searched for `libfoo-*.rlib` and dropped the extern.
#[test]
fn dependency_packages_reads_a_rename() {
    let toml = "[dependencies]\nserde = \"1\"\nfoo = { package = \"bar\", path = \"../bar\" }\nsub = { version = \"1\" }\n";
    let mut got = dependency_packages(toml);
    got.sort();
    assert_eq!(
        got,
        vec![
            ("foo".to_string(), "bar".to_string()),
            ("serde".to_string(), "serde".to_string()),
            ("sub".to_string(), "sub".to_string()),
        ]
    );
}

/// `cargo metadata`'s `target_directory` is the authority for a custom `[build]
/// target-dir` or a workspace's shared `target/`; the extractor reads just that field.
#[cfg(feature = "std")]
#[test]
fn target_directory_from_metadata_reads_the_field() {
    use std::path::PathBuf;
    let m = r#"{"packages":[],"target_directory":"/tmp/ws/target","version":1}"#;
    assert_eq!(target_directory_from_metadata(m), Some(PathBuf::from("/tmp/ws/target")));
    // A Windows-style path is JSON-escaped (`\\`), so the decoded value is `C:\ws\target`.
    let m2 = r#"{"target_directory":"C:\\ws\\target"}"#;
    assert_eq!(target_directory_from_metadata(m2), Some(PathBuf::from(r"C:\ws\target")));
    // A package's user-defined metadata prints before the root `target_directory`; a
    // nested `target_directory` must not shadow the real top-level one.
    let nested =
        r#"{"packages":[{"metadata":{"target_directory":"/wrong"}}],"target_directory":"/right"}"#;
    assert_eq!(target_directory_from_metadata(nested), Some(PathBuf::from("/right")));
    // A non-ASCII path is multi-byte; each byte must decode as one char, not as a
    // separate Latin-1 char (`artefácts` must stay `artefácts`, not `artefÃ¡cts`).
    let unicode = r#"{"target_directory":"artefácts"}"#;
    assert_eq!(target_directory_from_metadata(unicode), Some(PathBuf::from("artefácts")));
    // A `\uXXXX` escape decodes to the code point (`\u00e1` is `á`).
    let esc = r#"{"target_directory":"a\u00e1b"}"#;
    assert_eq!(target_directory_from_metadata(esc), Some(PathBuf::from("aáb")));
    // A `[` between two escaped quotes in a preceding description must not change
    // the brace depth and hide the root `target_directory`.
    let quoted = r#"{"packages":[{"description":"Parses the quoted \"[\" token"}],"target_directory":"/x/target"}"#;
    assert_eq!(target_directory_from_metadata(quoted), Some(PathBuf::from("/x/target")));
    assert_eq!(target_directory_from_metadata("{}"), None);
}
