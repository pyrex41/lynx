#!/usr/bin/env python3
"""Check that Shen/evaluation/trust-card.md matches the production checker.

The parser reads the Shen sources that scripts/runner.py loads, follows calls
from the production entry `sd.main`, and extracts every proof tag that the
dispatching rules accept. The card must name exactly those (form, rule) pairs.
This is a drift check on the documentation, not a soundness proof.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import re
import sys

EVAL = Path(__file__).resolve().parent
SHEN = EVAL.parent
CARD = EVAL / "trust-card.md"
RUNNER = SHEN / "scripts" / "runner.py"
ENTRY = "sd.main"

# Defines whose final clause pattern is the proof certificate. Each entry maps
# the define to how its certificate tags are read:
#   last - the final clause pattern is the proof, a bracket headed by a tag
#   any  - tags are bracket heads at any depth of the clause patterns
DISPATCH = {
    "sk.sequential-rule": "last",
    "sk.apply-rule": "last",
    "sk.pure-rule": "last",
    "sj.derive-scoped": "last",
    "sk.root-law-proof": "any",
    "sk.root-guarded-proof": "any",
    "sk.spawn-law-result": "any",
    "sk.spawn-guarded-result": "any",
}
TAG = re.compile(r"^[a-z][a-z0-9-]*$")
NOT_TAGS = {"ja", "jo", "ji", "found", "ok", "literal", "law"}
DELIMS = set("()[]{}")
STATUSES = {"checked", "trusted", "open"}


class CheckError(Exception):
    pass


def tokenize(text: str) -> list:
    toks: list = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith("\\\\", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise CheckError("unterminated string")
            toks.append(("str", text[i + 1:j]))
            i = j + 1
        elif c in DELIMS:
            toks.append(c)
            i += 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in DELIMS and text[j] != '"':
                j += 1
            toks.append(text[i:j])
            i = j
    return toks


def read(toks: list, i: int):
    t = toks[i]
    if isinstance(t, str) and t in "([{":
        close = {"(": ")", "[": "]", "{": "}"}[t]
        items = []
        i += 1
        while toks[i] != close:
            item, i = read(toks, i)
            items.append(item)
        return ("[" if t == "[" else t, items), i + 1
    return t, i + 1


def parse_defines(path: Path) -> dict:
    toks = tokenize(path.read_text())
    defines: dict = {}
    i = 0
    try:
        while i < len(toks):
            if toks[i] == "(" and toks[i + 1] == "define":
                name = toks[i + 2]
                i += 3
                clauses = []
                while toks[i] != ")":
                    pats = []
                    while toks[i] != "->":
                        pat, i = read(toks, i)
                        pats.append(pat)
                    i += 1
                    body, i = read(toks, i)
                    guard = None
                    if toks[i] == "where":
                        guard, i = read(toks, i + 1)
                    clauses.append((pats, body, guard))
                i += 1
                if name in defines:
                    raise CheckError(f"{path.name}: duplicate define {name}")
                defines[name] = clauses
            else:
                _, i = read(toks, i)
    except IndexError as error:
        raise CheckError(f"{path.name}: malformed Shen near token {i}") from error
    return defines


def atoms_in(node, out: set) -> set:
    if isinstance(node, str):
        out.add(node)
    elif isinstance(node, tuple) and node[0] != "str":
        for item in node[1]:
            atoms_in(item, out)
    return out


def clause_atoms(clause) -> set:
    pats, body, guard = clause
    out: set = set()
    for node in pats + [body] + ([guard] if guard is not None else []):
        atoms_in(node, out)
    return out


def heads_any_depth(node, out: list) -> list:
    if isinstance(node, tuple) and node[0] == "[":
        items = node[1]
        if items and isinstance(items[0], str) and TAG.match(items[0]) and items[0] not in NOT_TAGS:
            out.append(items[0])
        for item in items:
            heads_any_depth(item, out)
    elif isinstance(node, tuple) and node[0] == "(":
        for item in node[1]:
            heads_any_depth(item, out)
    return out


def tag_of(bracket) -> tuple | None:
    if not (isinstance(bracket, tuple) and bracket[0] == "["):
        return None
    items = bracket[1]
    if not items or not isinstance(items[0], str) or not TAG.match(items[0]):
        return None
    if items[0] in NOT_TAGS:
        return None
    if items[0] == "dictionary-roundtrip" and len(items) == 2 and isinstance(items[1], str):
        return ("dictionary-roundtrip " + items[1],)
    return (items[0],)


def dispatch_forms(name: str, clauses, mode: str) -> list:
    forms = []
    for pats, _, _ in clauses:
        if mode == "last":
            if not pats:
                continue
            found = tag_of(pats[-1])
            if found:
                forms.append(found[0])
        else:
            for tag in heads_any_depth(("(", pats), []):
                forms.append(tag)
    return forms


def reachable(defines: dict) -> set:
    seen = {ENTRY}
    todo = [ENTRY]
    while todo:
        name = todo.pop()
        for clause in defines.get(name, []):
            for ref in clause_atoms(clause):
                if ref in defines and ref not in seen:
                    seen.add(ref)
                    todo.append(ref)
    return seen


def load_runner_modules() -> list:
    spec = importlib.util.spec_from_file_location("lynx_shen_runner", RUNNER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return list(module.MODULES)


def card_section(text: str, heading: str) -> list:
    lines = text.splitlines()
    try:
        start = lines.index(heading) + 1
    except ValueError as error:
        raise CheckError(f"card has no section {heading!r}") from error
    out = []
    for line in lines[start:]:
        if line.startswith("## "):
            break
        out.append(line)
    return out


def table_rows(lines: list) -> list:
    rows = []
    for line in lines:
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if cells and all(set(c) <= set("-: ") for c in cells):
            continue
        rows.append(cells)
    return rows[1:]


def ticked(cell: str) -> str:
    m = re.fullmatch(r"`([^`]+)`", cell)
    if not m:
        raise CheckError(f"expected a backticked name, got {cell!r}")
    return m.group(1)


def main() -> int:
    errors: list = []
    modules = load_runner_modules()
    loaded = {}
    for file_name in modules:
        path = SHEN / "shen" / file_name
        if not path.exists():
            raise CheckError(f"runner loads missing file {path}")
        for name, clauses in parse_defines(path).items():
            if name in loaded:
                raise CheckError(f"{file_name}: {name} is also defined in {loaded[name][0]}")
            loaded[name] = (file_name, clauses)
    defines = {name: clauses for name, (_, clauses) in loaded.items()}
    if ENTRY not in defines:
        raise CheckError(f"dispatcher {ENTRY} is not in the loaded sources")

    live = reachable(defines)
    for rule in DISPATCH:
        if rule not in live:
            errors.append(f"dispatch define {rule} is not reachable from {ENTRY}")

    parsed = set()
    for rule, mode in DISPATCH.items():
        if rule not in defines:
            errors.append(f"dispatch define {rule} is not in the loaded sources")
            continue
        for form in dispatch_forms(rule, defines[rule], mode):
            parsed.add((form, rule))

    lines = CARD.read_text().splitlines()
    card_forms = {}
    for cells in table_rows(card_section(CARD.read_text(), "## Certificate forms")):
        if len(cells) < 3:
            errors.append(f"short certificate row: {cells!r}")
            continue
        form, rule, status = ticked(cells[0]), ticked(cells[1]), cells[2]
        if status not in STATUSES:
            errors.append(f"{form} in {rule}: status {status!r} is not one of {sorted(STATUSES)}")
        if (form, rule) in card_forms:
            errors.append(f"card names {form} in {rule} twice")
        card_forms[(form, rule)] = status

    for pair in sorted(parsed - set(card_forms)):
        errors.append(f"card omits certificate form {pair[0]!r} dispatched by {pair[1]}")
    for pair in sorted(set(card_forms) - parsed):
        errors.append(f"card names {pair[0]!r} in {pair[1]}, which the parser does not find")

    for rows_heading in ("## Production rules that are not certificate forms",
                         "## Disabled or experimental"):
        for cells in table_rows(card_section(CARD.read_text(), rows_heading)):
            name = ticked(cells[0])
            if rows_heading.startswith("## Disabled"):
                if name in live:
                    errors.append(f"{name} is listed as disabled but is reachable from {ENTRY}")
                if name not in defines and not any(
                        name in {n for n in parse_defines(p)} for p in (SHEN / "shen").glob("*.shen")):
                    errors.append(f"disabled entry {name} is not a define in shen/")
            elif name not in defines:
                errors.append(f"{name} is listed as a production rule but is not loaded")

    text = CARD.read_text()
    for token in ("NOT a soundness proof", "not a soundness proof"):
        if token in text:
            break
    else:
        errors.append("card must state that it is not a soundness proof")

    if errors:
        for error in errors:
            print(f"FAIL: {error}")
        print(f"trust card rejected: {len(errors)} problem(s)")
        return 1

    forms = len(parsed)
    print(f"certificate forms checked: {forms}")
    print(f"dispatch rules: {len(DISPATCH)}; loaded modules: {len(modules)}; reachable defines: {len(live)}")
    print(f"card rows: {len(card_forms)}")
    print("trust card matches the production dispatcher")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckError as error:
        print(f"FAIL: {error}")
        sys.exit(1)
