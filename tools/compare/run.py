#!/usr/bin/env python3
"""Give the same functions to verif, Kani and Verus, whole and with a bug in each.

    tools/compare/run.py [--only NAME,...] [--tools verif,kani,verus] [--long] [--write]

What is run is in `programs/`: `verif.rs` has the functions with their contracts and the
change that breaks each, `kani.rs` a harness for every one, and `verus.rs` the functions
once more in its own language. Every run starts from a source file and has no cache. A tool
that is not installed is left out; `KANI`, `VERUS` and `VERIF` say where one is.

`--long` asks for functions of more and more lines instead, and how long that takes.

`--write` puts the tables in `docs/comparison.md` and the README, between their markers.
"""

import argparse
import datetime
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LIMIT = 120

SPEC = "#![crate_type = \"lib\"]\nmacro_rules! spec { ($($c:ident : $b:expr),* $(,)?) => {}; }\n"
BRACES = r"\{(?:[^{}]|\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\})*\}"
CONTRACT = re.compile(r"[ \t]*spec! " + BRACES + r"\n?")


def sections(name):
    """The parts of a file, by the name after `//@`, each with the rest of that line."""
    text = (HERE / "programs" / name).read_text()
    out = {}
    for part in re.split(r"(?m)^//@ (?!loop )", text)[1:]:
        head, body = part.split("\n", 1)
        name, *rest = [x.strip() for x in head.split(" | ", 2)]
        out[name] = (rest, body)
    return out


def outside(text, pattern, change):
    """`text` with `change` made to what is not matched by `pattern`."""
    out, at = [], 0
    for m in pattern.finditer(text):
        out += [change(text[at : m.start()]), m.group()]
        at = m.end()
    return "".join(out + [change(text[at:])])


def broken(name, text, bug, pattern):
    old, new = bug
    found = sum(p.count(old) for p in pattern.split(text))
    if found != 1:
        sys.exit(f"{name}: `{old}` is there {found} times")
    return outside(text, pattern, lambda t: t.replace(old, new))


# What Verus reads and the compiler does not: a proof, and a clause up to the brace of a body.
PROOF = re.compile(r"(?s)// hint\n.*?// end\n|(?m:^) +(?:requires|ensures|invariant|decreases)\b.*?\n(?= *\{\n)")


def stop(pid):
    """End a process and all that it started, whatever group they are in."""
    children = {}
    for stat in Path("/proc").glob("[0-9]*/stat"):
        try:
            fields = stat.read_text().rsplit(")", 1)[1].split()
        except OSError:
            continue
        children.setdefault(int(fields[1]), []).append(int(stat.parent.name))
    left = [pid]
    for p in left:
        left += children.get(p, [])
    for p in left:
        try:
            os.kill(p, 9)
        except ProcessLookupError:
            pass


class Tool:
    def __init__(self, name, path):
        self.name, self.path = name, path

    def source(self, name, bug):
        rest, body = VERIF[name]
        if self.name == "verif":
            return SPEC + (broken(name, body, bug, CONTRACT) if bug else body)
        if self.name == "verus":
            if name not in VERUS:
                return None
            own, body = VERUS[name]
            if bug and own:
                bug = own[0].split(" => ", 1)
            body = broken(name, body, bug, PROOF) if bug else body
            return "use vstd::prelude::*;\nverus! {\n" + body + "}\n"
        if name not in KANI:
            return None
        harness = KANI[name][1]
        loops = re.findall(r"(?m)^//@ loop (.*)\n", harness)
        harness = re.sub(r"(?m)^//@ loop .*\n", "", harness)
        if bug:
            body = broken(name, body, bug, CONTRACT)

        def strip(m):
            inner = m.group().startswith("    ") and "invariant:" in m.group()
            return loops.pop(0) + "\n" if inner and loops else ""

        head = "#![allow(dead_code)]\n"
        if "loop_invariant" in KANI[name][1]:
            head += "#![feature(stmt_expr_attributes, proc_macro_hygiene)]\n"
        return head + CONTRACT.sub(strip, body) + "\n" + harness

    def command(self, file, name, text):
        if self.name == "verif":
            return [self.path, str(file), "--edition", "2024", "--no-cache", "--function", name]
        if self.name == "verus":
            return [self.path, "--crate-type=lib", str(file)]
        more = ["-Z", "loop-contracts"] if "loop_invariant" in text else []
        return [self.path, str(file), *more]

    def verdict(self, code, out):
        if code is None:
            return "time"
        if self.name == "verif":
            last = re.search(r"(\d+) verified, (\d+) failed, (\d+) incomplete, (\d+) skipped", out)
            if not last:
                return "error"
            ok, bad, open_, skipped = map(int, last.groups())
            return "found" if bad else "unknown" if open_ else "refused" if skipped or not ok else "proved"
        if self.name == "verus":
            last = re.search(r"(\d+) verified, (\d+) errors", out)
            # Without the count it did not get as far as a proof.
            return "refused" if not last else "found" if last.group(2) != "0" else "proved"
        if "VERIFICATION:- SUCCESSFUL" in out:
            return "proved"
        if "unwinding assertion" in out and re.search(r"Failed Checks: unwinding", out):
            return "bound"
        return "found" if "VERIFICATION:- FAILED" in out else "refused"

    def run(self, name, bug, dir):
        text = self.source(name, bug)
        return self.ask(name, text, dir) if text else ("absent", 0.0, "")

    def ask(self, name, text, dir):
        file = Path(dir) / f"{name}.rs"
        file.write_text(text)
        start = time.monotonic()
        proc = subprocess.Popen(self.command(file, name, text), cwd=dir, text=True, env=ENV,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        try:
            out, _ = proc.communicate(timeout=LIMIT)
            code = proc.returncode
        except subprocess.TimeoutExpired:
            stop(proc.pid)
            out, _ = proc.communicate()
            code = None
        return (self.verdict(code, out), time.monotonic() - start, out)


# Functions of any length: the line that is there for each element of `a`, and by how much it
# makes the result larger at most.
LONG = {"sums": ("s += a[{}] as u32;", 255), "branches": ("if a[{}] > 100 {{ s += 1; }}", 1)}
SIZES = (16, 32, 64, 128, 256, 512)


def long_function(tool, kind, n, most):
    """`n` lines after one another, and that the result is no more than `most`."""
    line, _ = LONG[kind]
    lines = "\n".join("    " + line.format(i) for i in range(n))
    body = f"{{\n    let mut s = 0u32;\n{lines}\n    s\n}}\n"
    head = f"fn {kind}(a: &[u8; {n}]) ->"
    if tool.name == "verif":
        return f"{SPEC}spec! {{ ensures: ret <= {most} }}\npub {head} u32 {body}"
    if tool.name == "kani":
        return (f"{head} u32 {body}\n#[kani::proof]\nfn check() {{\n"
                f"    let a: [u8; {n}] = kani::any();\n    assert!({kind}(&a) <= {most});\n}}\n")
    # Its own limit ends before the time does.
    return (f"use vstd::prelude::*;\nverus! {{\n#[verifier::rlimit(infinity)]\n"
            f"{head} (ret: u32)\n    ensures ret <= {most},\n{body}}}\n")


def long_functions(tools):
    """A table of how long each tool needs for more and more lines."""
    out = ["| | lines | " + " | ".join(NAMES[t.name] for t in tools) + " |",
           "|---|---|" + "---|" * len(tools)]
    with tempfile.TemporaryDirectory() as dir:
        for kind, (_, each) in LONG.items():
            late = set()
            for n in SIZES:
                cells = []
                for t in tools:
                    if t in late:
                        cells.append("—")
                        continue
                    said, took, _ = t.ask(kind, long_function(t, kind, n, each * n), dir)
                    print(f"{kind:10}{n:4} {t.name:7}{said:9}{took:7.2f}", flush=True)
                    if said != "proved":
                        late.add(t)
                    # With one less it is false.
                    elif t.ask(kind, long_function(t, kind, n, each * n - 1), dir)[0] == "proved":
                        sys.exit(f"{t.name} proved what is false of {n} {kind}")
                    cells.append(f"{took:.2f} s" if said == "proved" else SAID.get(said, said))
                out.append(f"| {kind} | {n} | " + " | ".join(cells) + " |")
    return out


def find(name, *guesses):
    for g in [os.environ.get(name.upper()), *guesses]:
        if g and (path := shutil.which(g)):
            return Tool(name, path)
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--only", default="")
    ap.add_argument("--tools", default="verif,kani,verus")
    ap.add_argument("--show", action="store_true", help="print what a tool said")
    ap.add_argument("--long", action="store_true", help="functions of more and more lines")
    ap.add_argument("--write", action="store_true", help="put the tables in the documents")
    args = ap.parse_args()
    known = {
        "verif": find("verif", str(ROOT / "target/release/cargo-verif")),
        "kani": find("kani", "kani"),
        "verus": find("verus", "verus"),
    }
    tools = [known[t] for t in args.tools.split(",") if known[t]]
    if args.long:
        lines = long_functions(tools)
        print("\n".join(lines))
        if args.write:
            into("docs/comparison.md", [*lines, "", measured(tools)], "long")
        return
    names = [n for n in VERIF if not args.only or n in args.only.split(",")]
    rows = {}
    with tempfile.TemporaryDirectory() as dir:
        for name in names:
            old, new = VERIF[name][0][1].split(" => ", 1) if VERIF[name][0][1].count(" => ") == 1 else BUGS[name]
            for tool in tools:
                rows[name, tool.name] = whole, bug = [tool.run(name, b, dir) for b in (None, (old, new))]
                print(f"{name:16}{tool.name:7}{whole[0]:9}{whole[1]:6.2f}  {bug[0]:9}{bug[1]:6.2f}", flush=True)
                if args.show:
                    print(whole[2][-3000:], bug[2][-3000:])
    print("\n".join(summary(names, tools, rows)))
    if args.write:
        write(names, tools, rows)


def is_bounded(tool, name):
    """Whether the harness is for a few elements where the function takes any number."""
    return tool.name == "kani" and "bounded" in KANI[name][0]


def summary(names, tools, rows):
    """One row a tool: what it said of all of the functions."""
    out = ["| | proved | of those, only up to a bound | bugs found | wrong answers | time |",
           "|---|---|---|---|---|---|"]
    for t in tools:
        proved = [n for n in names if rows[n, t.name][0][0] == "proved"]
        bounded = sum(is_bounded(t, n) for n in proved)
        found = sum(rows[n, t.name][1][0] == "found" for n in proved)
        wrong = sum(rows[n, t.name][1][0] == "proved" for n in names)
        took = sum(rows[n, t.name][0][1] for n in names)
        out.append(f"| {NAMES[t.name]} | {len(proved)} of {len(names)} | {bounded} | {found}"
                   f" | {wrong} | {took:.0f} s |")
    return out


SAID = {"found": "not proved", "refused": "not read", "time": "no answer in time",
        "absent": "—", "unknown": "not decided", "bound": "not up to the bound"}


def table(names, tools, rows):
    """One row a function: how long each tool took to prove it, or what it said instead."""
    out = ["| | " + " | ".join(NAMES[t.name] for t in tools) + " |", "|---|" + "---|" * len(tools)]
    for n in names:
        cells = []
        for t in tools:
            whole, took, _ = rows[n, t.name][0]
            limit = " *" if is_bounded(t, n) else ""
            cells.append(f"{took:.2f} s{limit}" if whole == "proved" else SAID.get(whole, whole))
        out.append(f"| `{n}` | " + " | ".join(cells) + " |")
    return out


def beside(names):
    """How many lines there are for each tool beside the functions and their contracts."""
    def count(texts):
        return sum(1 for text in texts for line in text.splitlines()
                   if line.strip() and line.strip() not in ("// hint", "// end"))
    # In `verif.rs` a block inside a function is about a loop.
    loops = [m.group() for n in names for m in CONTRACT.finditer(VERIF[n][1])
             if m.group().startswith("    ")]
    proof = re.compile(r"(?s)// hint\n.*?// end\n|(?m:^) +(?:invariant|decreases)\b.*?\n(?= *\{\n)")
    hints = [m.group() for n in names if n in VERUS for m in proof.finditer(VERUS[n][1])]
    return (f"Beside the functions and their contracts there are {count(loops)} lines for `verif`,"
            f" which are the invariants of loops, and {count(hints)} for Verus: invariants, lemmas and"
            f" assertions. The harnesses for Kani have {count(KANI[n][1] for n in names if n in KANI)}"
            " lines, and what the contract says is in them.")


def version(tool):
    flag = ["verif", "--version"] if tool.name == "verif" else ["--version"]
    try:
        out = subprocess.run([tool.path, *flag], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return "?"
    words = (out.stdout or out.stderr).split()
    return next((w for w in words if re.match(r"\d+\.\d+", w)), "?")


def measured(tools):
    with_ = ", ".join(f"{NAMES[t.name]} {version(t)}" for t in tools)
    return (f"Measured on {datetime.date.today().isoformat()} with {with_}, on {os.cpu_count()}"
            f" processors. No run may take longer than {LIMIT} s.")


def write(names, tools, rows):
    short = summary(names, tools, rows)
    into("README.md", short)
    each = ["Seconds until a function was proved. A `*` is a proof up to a bound.", ""]
    into("docs/comparison.md", [*short, "", measured(tools), "", beside(names), "", *each, *table(names, tools, rows)])


def into(name, lines, marker="compare"):
    """Put lines between the markers of a document."""
    begin, end = f"<!-- {marker}:begin -->\n", f"<!-- {marker}:end -->"
    text = (ROOT / name).read_text()
    if text.count(begin) != 1 or text.count(end) != 1:
        sys.exit(f"{name} needs one {begin.strip()} and one {end}")
    head, rest = text.split(begin)
    (ROOT / name).write_text(head + begin + "\n".join(lines) + "\n" + rest[rest.index(end):])


NAMES = {"verif": "`verif`", "kani": "Kani", "verus": "Verus"}
BUGS = {"next_light": ("Light::Yellow => Light::Red", "Light::Yellow => Light::Green")}
VERIF, KANI, VERUS = (sections(f"{t}.rs") for t in ("verif", "kani", "verus"))
# Verus runs out of its usual stack for 512 lines, long before the time is up.
ENV = {"RUST_MIN_STACK": str(2 << 30), **os.environ}

if __name__ == "__main__":
    main()
