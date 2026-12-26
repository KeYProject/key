#!/usr/bin/env python3
"""Inventory and validate DOC_COMMENT documentation in KeY .key rule files.

Usage:
    taclet_docs.py list FILE...
    taclet_docs.py check [--names FILE] FILE...

The parser is deliberately small: it understands the brace nesting of
``\\rules(...) { ... }`` blocks, ignores ordinary comments, and keeps
``/*! ... */`` DOC_COMMENTs so they can be associated with the taclet name that
follows them.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path

JLS_URL = re.compile(
    r"https://docs\.oracle\.com/javase/specs/jls/se25/html/"
    r"jls-\d+\.html#jls-\d+(?:\.\d+)*"
)
API_URL = re.compile(
    r"https://docs\.oracle\.com/en/java/javase/25/docs/api/java\.base/"
    r"java/lang/[A-Za-z0-9_.]+\.html(?:#[A-Za-z0-9_().-]+)?"
)
DOC_URL = re.compile(f"(?:{JLS_URL.pattern})|(?:{API_URL.pattern})")
MARKDOWN_SPEC = re.compile(
    rf"\[[^\]]+\]\((?:{JLS_URL.pattern})|(?:{API_URL.pattern})\)"
)
TACLET_RE = re.compile(
    r"^[ \t]*([A-Za-z_][A-Za-z0-9_#]*)[ \t]*(\([^)]*\))?[ \t]*\{[ \t]*$"
)
SENTENCE_END = re.compile(r"[.!?](?=\s|$)")


@dataclass
class DocComment:
    start: int
    end: int
    text: str


@dataclass
class Taclet:
    path: Path
    line: int
    name: str
    doc: DocComment | None


def _blank(chars: list[str], start: int, end: int) -> None:
    for pos in range(start, end):
        if chars[pos] != "\n":
            chars[pos] = " "


def scan_file(path: Path) -> tuple[list[DocComment], str]:
    """Return all DOC_COMMENTs and a comment-blanked copy of the file."""
    text = path.read_text(encoding="utf-8")
    chars = list(text)
    docs: list[DocComment] = []
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("/*!", i):
            end = text.find("*/", i + 3)
            if end == -1:
                end = n - 2
            end += 2
            docs.append(DocComment(i, end, text[i:end]))
            _blank(chars, i, end)
            i = end
        elif text.startswith("/*", i):
            end = text.find("*/", i + 2)
            if end == -1:
                end = n - 2
            end += 2
            _blank(chars, i, end)
            i = end
        elif text.startswith("//", i):
            end = text.find("\n", i)
            if end == -1:
                end = n
            _blank(chars, i, end)
            i = end
        else:
            i += 1
    return docs, "".join(chars)


def find_taclets(path: Path) -> list[Taclet]:
    docs, clean = scan_file(path)
    lines = clean.split("\n")
    offsets: list[int] = []
    pos = 0
    for line in lines:
        offsets.append(pos)
        pos += len(line) + 1

    result: list[Taclet] = []
    depth = 0
    in_rules = False

    def attached_doc(at: int) -> DocComment | None:
        candidates = [d for d in docs if d.end <= at]
        if not candidates:
            return None
        doc = max(candidates, key=lambda d: d.end)
        if clean[doc.end:at].strip():
            return None
        return doc

    for index, line in enumerate(lines):
        if re.search(r"\\rules\s*[({]", line):
            in_rules = True
        elif in_rules and depth == 1:
            match = TACLET_RE.match(line)
            if match:
                at = offsets[index]
                result.append(
                    Taclet(path, index + 1, match.group(1), attached_doc(at))
                )
        for char in line:
            if char == "{":
                depth += 1
            elif char == "}":
                depth -= 1
                if in_rules and depth == 0:
                    in_rules = False
    return result


def doc_body(doc: DocComment) -> str:
    body = doc.text[3:-2]
    return "\n".join(line.strip() for line in body.splitlines()).strip()


def prose_and_examples(body: str) -> tuple[str, str]:
    lines = body.splitlines()
    jls_at = next(
        (i for i, line in enumerate(lines) if DOC_URL.search(line)), len(lines)
    )
    prose = "\n".join(lines[:jls_at]).strip()
    examples = "\n".join(lines[jls_at + 1:]).strip()
    return prose, examples


def count_sentences(prose: str) -> int:
    if not prose:
        return 0
    return len(SENTENCE_END.findall(prose))


def fenced_example(examples: str, label: str) -> tuple[str, str | None]:
    """Return (status, language) for a Markdown example block after label."""
    lines = examples.splitlines()
    label_at = next((i for i, line in enumerate(lines) if line.strip() == label), None)
    if label_at is None:
        if any(line.strip().startswith(label) for line in lines):
            return "inline", None
        return "missing", None

    fence_at = label_at + 1
    while fence_at < len(lines) and not lines[fence_at].strip():
        fence_at += 1
    if fence_at >= len(lines) or not lines[fence_at].strip().startswith("```"):
        return "no-fence", None

    fence = lines[fence_at].strip()
    language = fence[3:].strip().lower() or None
    close_at = fence_at + 1
    while close_at < len(lines):
        closing = lines[close_at].strip()
        if closing.startswith("```") and not closing.strip("`"):
            content = "\n".join(lines[fence_at + 1:close_at]).strip()
            if not content:
                return "empty-fence", language
            return "ok", language
        close_at += 1
    return "unclosed-fence", language


def validate(taclet: Taclet, require_doc: bool) -> list[str]:
    problems: list[str] = []
    if taclet.doc is None:
        if require_doc:
            problems.append("missing DOC_COMMENT")
        return problems

    body = doc_body(taclet.doc)
    prose, examples = prose_and_examples(body)
    sentences = count_sentences(prose)

    if not MARKDOWN_SPEC.search(body):
        problems.append("missing Markdown JLS or Java SE 25 Javadoc link")

    for label in ("Matches:", "Replaces:"):
        status, language = fenced_example(examples, label)
        if status == "missing":
            problems.append(f"missing '{label}' example block")
        elif status == "inline":
            problems.append(f"'{label}' must be followed by a fenced code block")
        elif status == "no-fence":
            problems.append(f"'{label}' is not followed by a fenced code block")
        elif status == "empty-fence":
            problems.append(f"'{label}' contains an empty code block")
        elif status == "unclosed-fence":
            problems.append(f"'{label}' has an unclosed code block")
        elif language != "java":
            problems.append(f"'{label}' code block must be tagged java")

    if sentences < 1:
        problems.append("missing prose paragraph")
    elif sentences > 3:
        problems.append(f"prose has {sentences} sentences (expected 1-3)")
    if "\\find(" in examples or "\\replacewith(" in examples:
        problems.append("examples look like verbatim taclet fragments")
    return problems


def read_names(path: Path) -> set[str]:
    return {
        line.strip()
        for line in path.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    }


def cmd_list(args: argparse.Namespace) -> int:
    for path in args.files:
        taclets = find_taclets(path)
        print(f"### {path}: {len(taclets)} definitions")
        for taclet in taclets:
            status = "doc" if taclet.doc else "-"
            print(f"{taclet.line}\t{taclet.name}\t{status}")
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    names = read_names(args.names) if args.names else None
    failures = 0
    checked = 0
    for path in args.files:
        for taclet in find_taclets(path):
            if names is not None and taclet.name not in names:
                continue
            checked += 1
            problems = validate(taclet, require_doc=names is not None or args.all)
            for problem in problems:
                failures += 1
                print(f"{path}:{taclet.line}: {taclet.name}: {problem}")
    if failures:
        print(f"\n{failures} problem(s) in {checked} checked definition(s).")
        return 1
    print(f"OK: {checked} definition(s) checked.")
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    list_parser = sub.add_parser("list", help="list active taclets and doc status")
    list_parser.add_argument("files", nargs="+", type=Path)
    list_parser.set_defaults(func=cmd_list)

    check_parser = sub.add_parser("check", help="validate attached DOC_COMMENTs")
    check_parser.add_argument(
        "--names",
        type=Path,
        help="only check the names in this file (one per line) and require docs",
    )
    check_parser.add_argument(
        "--all",
        action="store_true",
        help="require a DOC_COMMENT for every active taclet",
    )
    check_parser.add_argument("files", nargs="+", type=Path)
    check_parser.set_defaults(func=cmd_check)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
