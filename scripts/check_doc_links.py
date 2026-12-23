#!/usr/bin/env python3
"""Check that what the documents point at is there.

    python3 scripts/check_doc_links.py [FILE...]

In every Markdown file of the repository, or the ones that are named:

* a link to a file, and to a heading of it, leads somewhere;
* a path of the repository in `code` exists, and so does each entry of a drawn tree.

Links to other sites are not followed: that would fail for reasons that are not here.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FENCE = re.compile(r"^\s*(```|~~~)")
# Text between runs of backticks of one length. A link in there is an example of one.
CODE = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)")
LINK = re.compile(r"\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
PATH = re.compile(r"(?:src|tests|docs|examples|scripts|tools|verif-arithmetic|\.github)/[\w./-]*")
TREE = re.compile(r"^((?:[│ ]   )*)(?:├── |└── )(\S+)")


def lines_of(path):
    """Each line with its number, and whether it is in a fenced block."""
    fenced = False
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if FENCE.match(line):
            fenced = not fenced
        else:
            yield n, line, fenced


def anchors(path):
    """The anchors that GitHub makes of the headings."""
    seen, out = {}, set()
    for _, line, fenced in lines_of(path):
        if fenced or not re.match(r"#{1,6} ", line):
            continue
        name = re.sub(r"[^\w -]", "", line.lstrip("#").strip().lower()).replace(" ", "-")
        n = seen.get(name, 0)
        seen[name] = n + 1
        out.add(name if n == 0 else f"{name}-{n}")
    return out


def check(path):
    tree = []
    for n, line, fenced in lines_of(path):
        where = f"{path.relative_to(ROOT)}:{n}"
        if fenced:
            entry = TREE.match(line)
            if entry:
                depth = len(entry[1]) // 4
                tree[depth:] = [entry[2]]
                if not ROOT.joinpath(*tree).exists():
                    yield f"{where}: `{'/'.join(tree)}` is not there"
            continue
        for _, code in CODE.findall(line):
            if PATH.fullmatch(code) and not (ROOT / code).exists():
                yield f"{where}: `{code}` is not there"
        for link in LINK.findall(CODE.sub("", line)):
            if re.match(r"[a-z]+:", link):
                continue
            file, _, heading = link.partition("#")
            to = path.parent / file if file else path
            if not to.exists():
                yield f"{where}: there is no `{file}`"
            elif heading and to.suffix == ".md" and heading not in anchors(to):
                yield f"{where}: `{to.name}` has no heading `#{heading}`"


def main(files):
    if not files:
        tracked = ["git", "ls-files", "--cached", "--others", "--exclude-standard", "*.md"]
        out = subprocess.run(tracked, cwd=ROOT, check=True, capture_output=True, text=True)
        files = [f for f in out.stdout.split() if (ROOT / f).exists()]
    problems = [p for f in files for p in check((ROOT / f).resolve())]
    print("\n".join(problems) or f"{len(files)} documents point at what is there")
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
