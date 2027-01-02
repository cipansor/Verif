#!/usr/bin/env python3
"""Write down which methods the traits and the types of the standard library have.

    python3 scripts/library_methods.py <library>... > src/mir/exec/library_methods.txt

Each `<library>` is the `library` directory of a `rust-src` component, as in
`$(rustc --print sysroot)/lib/rustlib/src/rust/library`. Give those of every compiler whose MIR is
read: a name that only one of them has counts. A contract is not compiled, so what `x.m()` in it
means is for Verif to find out (`src/mir/exec/probe.rs`).
"""

import collections
import pathlib
import re
import sys

MODIFIERS = r"(?:const\s+|unsafe\s+|auto\s+|async\s+)*"
GENERICS = r"(?:<[^({]*>)?"
# Code for one platform, and code that is in no library that is built.
LEFT_OUT = {"tests", "benches", "sys", "core_arch", "coretests", "alloctests"}


def without_comments(text):
    text = re.sub(r"//[^\n]*", "", text)
    return re.sub(r"/\*.*?\*/", "", text, flags=re.S)


def block(text, start):
    """What is in the braces that open at `start`."""
    depth = 0
    for i in range(start, len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return text[start + 1 : i]
    return text[start + 1 :]


def methods(body):
    """The methods right in a block, each with `!` if it takes the value and `?` if that is not
    said by its `self` alone."""
    depth = 0
    for m in re.finditer(rf"[{{}}]|\bfn\s+(\w+)\s*{GENERICS}\s*\(\s*([^,)]*)", body):
        if m.group(1) is None:
            depth += 1 if m.group(0) == "{" else -1
        elif depth == 0:
            first = re.sub(r"'\w+\s*", "", m.group(2).strip())
            if re.fullmatch(r"(mut\s+)?self", first):
                yield m.group(1) + "!"
            elif re.fullmatch(r"&\s*(mut\s+)?self", first):
                yield m.group(1)
            elif re.match(r"(mut\s+)?self\s*:", first):
                yield m.group(1) + "?"


def main(libraries):
    traits = collections.defaultdict(set)
    own = set()
    for library in map(pathlib.Path, libraries):
        for part in ("core", "alloc", "std"):
            for path in sorted((library / part / "src").rglob("*.rs")):
                if LEFT_OUT & set(path.relative_to(library).parts):
                    continue
                text = without_comments(path.read_text())
                for m in re.finditer(rf"\bpub\s+{MODIFIERS}trait\s+(\w+)[^;{{]*{{", text):
                    traits[m.group(1)].update(methods(block(text, m.end() - 1)))
                # Those of numbers are made by macros. One in a trait is not `pub`.
                is_own = rf"\bpub\s+{MODIFIERS}fn\s+(\w+)\s*{GENERICS}\s*\(\s*(?:&\s*(?:'\w+\s*)?)?(?:mut\s+)?self\b"
                own.update(m.group(1) for m in re.finditer(is_own, text))
    print("-", *sorted(own))
    for name, all_of_it in sorted(traits.items()):
        print(name, *sorted(all_of_it))


if __name__ == "__main__":
    main(sys.argv[1:])
