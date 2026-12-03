#!/usr/bin/env python3
"""Standalone structural dictionary elaborator for the even/odd fixture.

This deliberately does not evaluate proof rules or participate in acceptance.
It parses S-expressions to trees, replaces repeated subtrees with static names,
then expands the names structurally and compares trees.
"""

from collections import Counter
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "svbench_even_odd.sexp"
COMPACT = HERE / "svbench_even_odd.compact.sexp"


def parse(text):
    tokens = []
    i = 0
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
        elif c in "()":
            tokens.append(c)
            i += 1
        elif c == '"':
            start = i
            i += 1
            escaped = False
            while i < len(text):
                if escaped:
                    escaped = False
                elif text[i] == "\\":
                    escaped = True
                elif text[i] == '"':
                    i += 1
                    break
                i += 1
            else:
                raise ValueError("unterminated string")
            tokens.append(text[start:i])
        else:
            start = i
            while i < len(text) and not text[i].isspace() and text[i] not in "()":
                i += 1
            tokens.append(text[start:i])

    stack = []
    roots = []
    for token in tokens:
        if token == "(":
            stack.append([])
        elif token == ")":
            if not stack:
                raise ValueError("unmatched close parenthesis")
            node = stack.pop()
            (stack[-1] if stack else roots).append(node)
        else:
            (stack[-1] if stack else roots).append(token)
    if stack or len(roots) != 1:
        raise ValueError("unclosed list or multiple root expressions")
    return roots[0]


def render(node):
    if isinstance(node, str):
        return node
    if not node:
        return "()"
    return "(" + " ".join(render(child) for child in node) + ")"


def walk(node):
    yield node
    if isinstance(node, list):
        for child in node:
            yield from walk(child)


def tree_key(node):
    if isinstance(node, str):
        return ("atom", node)
    return ("list", tuple(tree_key(child) for child in node))


def expand(node, definitions, active=()):
    if isinstance(node, list) and len(node) == 2 and node[0] == "use":
        name = node[1]
        if name not in definitions:
            raise ValueError(f"unbound static name: {name}")
        if name in active:
            raise ValueError(f"cyclic static definition: {name}")
        return expand(definitions[name], definitions, active + (name,))
    if isinstance(node, list):
        return [expand(child, definitions, active) for child in node]
    return node


def main():
    original_text = SOURCE.read_text()
    original = parse(original_text)

    counts = Counter(tree_key(node) for node in walk(original) if isinstance(node, list))
    representatives = {}
    for node in walk(original):
        if isinstance(node, list):
            representatives.setdefault(tree_key(node), node)

    # Static structural dictionary: choose only repeated proper subtrees with
    # positive byte savings after accounting for the definition and each use.
    candidates = []
    for key, count in counts.items():
        if count < 2:
            continue
        node = representatives[key]
        source_size = len(render(node))
        candidates.append((count * source_size, source_size, key, node))
    candidates.sort(key=lambda item: (-item[0], -item[1], repr(item[2])))

    def make_compressed(node, names):
        def compress(current, root=False):
            if not root and isinstance(current, list):
                name = names.get(tree_key(current))
                if name is not None:
                    return ["use", name]
            if isinstance(current, list):
                return [compress(child) for child in current]
            return current

        return compress(node, root=True)

    def encoded_size(selected):
        names = {key: f"d{index}" for index, (key, _) in enumerate(selected)}
        definitions = {
            name: make_compressed(node, names)
            for (key, node), name in zip(selected, names.values())
        }
        compact_root = make_compressed(original, names)
        compact = ["shared", [[name, definition] for name, definition in definitions.items()], compact_root]
        return len(render(compact).encode()), names, definitions, compact_root

    selected = []
    best_size, names, definitions, compact_root = encoded_size(selected)
    for _, _, key, node in candidates:
        trial_size, trial_names, trial_definitions, trial_root = encoded_size(selected + [(key, node)])
        if trial_size < best_size:
            selected.append((key, node))
            best_size, names, definitions, compact_root = (
                trial_size, trial_names, trial_definitions, trial_root
            )

    # Keep names deterministic and definitions lexically available at the
    # wrapper scope. They are inert syntax, not proof-context bindings.
    definitions = {
        name: definitions[name] for name in sorted(definitions, key=lambda n: int(n[1:]))
    }

    def compress(node, root=False):
        if not root and isinstance(node, list):
            name = names.get(tree_key(node))
            if name is not None:
                return ["use", name]
        if isinstance(node, list):
            return [compress(child) for child in node]
        return node

    compact = ["shared", [[name, definition] for name, definition in definitions.items()], compact_root]
    compact_text = render(compact) + "\n"
    COMPACT.write_text(compact_text)

    # Decode only the explicit inert wrapper and expand names by AST substitution.
    decoded = parse(compact_text)
    if not (isinstance(decoded, list) and len(decoded) == 3 and decoded[0] == "shared"):
        raise ValueError("bad static dictionary wrapper")
    decoded_definitions = {}
    for pair in decoded[1]:
        if not (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], str)):
            raise ValueError("malformed static dictionary entry")
        if pair[0] in decoded_definitions:
            raise ValueError(f"duplicate static name: {pair[0]}")
        decoded_definitions[pair[0]] = pair[1]
    expanded = expand(decoded[2], decoded_definitions)
    if expanded != original:
        raise AssertionError("expanded structural AST differs from original")

    print(f"original source: {len(original_text.encode())} bytes, {len(original_text.splitlines())} lines")
    minified_size = len(render(original).encode()) + 1
    print(f"original minified: {minified_size} bytes")
    print(f"reduction against minified: {100 * (1 - len(compact_text.encode()) / minified_size):.1f}%")
    print(f"compact source:  {len(compact_text.encode())} bytes, {len(compact_text.splitlines())} line")
    print(f"source reduction: {100 * (1 - len(compact_text.encode()) / len(original_text.encode())):.1f}%")
    print(f"static definitions: {len(definitions)}")
    print("AST equality: exact")


if __name__ == "__main__":
    main()
