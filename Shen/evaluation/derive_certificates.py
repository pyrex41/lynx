#!/usr/bin/env python3
"""Rebuild original-law Shen certificates from committed proof sources."""

import argparse
import hashlib
import json
from pathlib import Path


def read_json(path):
    return json.loads(Path(path).read_text())


def law_key(module, name, arity):
    return f"{module}.laws.{name}/{arity}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", required=True, type=Path)
    parser.add_argument("--wave", required=True, type=Path)
    parser.add_argument("--proofs", required=True, type=Path)
    parser.add_argument("--examples", required=True, type=Path)
    parser.add_argument("--captures", required=True, type=Path)
    parser.add_argument("--otp", required=True)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()

    inventory = read_json(args.inventory)
    if args.otp != "29":
        raise SystemExit("this certificate map is pinned to OTP 29")
    if len(inventory.get("laws", [])) != 113:
        raise SystemExit("expected the pinned 113-law inventory")
    pin = next(
        pin for pin in inventory["pins"] if pin["otp"].split(".")[0] == args.otp
    )
    laws = inventory["laws"]
    keys = {
        law_key(law["module"], law["name"], law["arity"]): law for law in laws
    }

    # Captures bind proof.source to the current checked-in example bytes.
    example_hashes = {
        hashlib.sha256(path.read_bytes()).hexdigest()
        for path in args.examples.rglob("*.exs")
    }
    attached = {}
    capture_files = sorted(args.captures.rglob("*.json"))
    if not capture_files:
        raise SystemExit(f"no ported-example captures found under {args.captures}")
    by_name_arity = {}
    for law in laws:
        by_name_arity.setdefault((law["name"], law["arity"]), []).append(law)

    for capture_path in capture_files:
        capture = read_json(capture_path)
        if capture.get("otp") != pin["otp"] or capture.get("elixir") != pin["elixir"]:
            raise SystemExit(f"{capture_path}: capture has the wrong toolchain pin")
        if capture.get("source_sha256") not in example_hashes:
            raise SystemExit(
                f"{capture_path}: source hash does not match a committed example"
            )
        for file in capture.get("files", []):
            for node in file.get("contents", []):
                if node.get("kind") != "theorem":
                    continue
                source = node.get("proof", {}).get("source")
                if not isinstance(source, str) or not source:
                    raise SystemExit(
                        f"{capture_path}: missing proof.source for "
                        f"{file['module']}.{node.get('name')}"
                    )
                candidates = by_name_arity.get(
                    (node["name"], len(node.get("params", []))), []
                )
                if not candidates:
                    # The ported tree can contain laws outside this pinned source
                    # inventory. They are captured but are not original-law rows.
                    continue
                if len(candidates) != 1:
                    exact = [
                        law
                        for law in candidates
                        if law["module"] + ".laws" == file["module"]
                    ]
                    if len(exact) != 1:
                        raise SystemExit(
                            f"ambiguous original law for {file['module']}."
                            f"{node['name']}/{len(node.get('params', []))}"
                        )
                    law = exact[0]
                else:
                    law = candidates[0]
                key = law_key(law["module"], law["name"], law["arity"])
                previous = attached.get(key)
                if previous is not None and previous != source:
                    raise SystemExit(f"conflicting attached proofs for {key}")
                attached[key] = source

    certificates = {}

    def add(key, source):
        if key not in keys:
            raise SystemExit(f"certificate source refers to unknown law: {key}")
        if not isinstance(source, str) or not source:
            raise SystemExit(f"empty certificate source for {key}")
        previous = certificates.get(key)
        if previous is not None and previous != source:
            raise SystemExit(f"certificate sources disagree for {key}")
        certificates[key] = source

    # The checkpoint is the committed explicit law-to-proof-file manifest.
    for key, relative_path in sorted(read_json(args.wave).items()):
        proof_path = args.proofs / relative_path
        if not proof_path.is_file():
            raise SystemExit(f"checkpoint proof file is missing: {proof_path}")
        add(key, proof_path.read_bytes().decode("utf-8"))

    # The current ported examples' evaluated proof.source values are captured
    # before checking. Their source hashes above bind them to committed examples.
    for key, source in sorted(attached.items()):
        if key not in certificates:
            add(key, source)

    # OTP 29's list fixtures are committed proof files whose law names are
    # unambiguous in the inventory.
    for law in laws:
        path = args.proofs / f"otp29_{law['name']}.sexp"
        if path.is_file():
            key = law_key(law["module"], law["name"], law["arity"])
            if key not in certificates:
                add(key, path.read_bytes().decode("utf-8"))

    # Use the committed source directly for Ackermann04's stale old-map entry.
    ackermann04_key = "Elixir.SVBench.AckermannTest.laws.ackermann04/2"
    ackermann04_path = args.proofs / "svbench_ackermann04.sexp"
    add(
        ackermann04_key,
        ackermann04_path.read_bytes().decode("utf-8"),
    )

    if not certificates:
        raise SystemExit("no original-law certificates were derived")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(
        json.dumps(dict(sorted(certificates.items())), indent=2) + "\n"
    )
    print(
        f"Generated {len(certificates)} certificates from committed sources "
        f"({len(attached)} captured example proof attachments, "
        f"{len(read_json(args.wave))} checkpoint mappings, OTP 29 proof files, "
        "and Ackermann04)."
    )
    missing = [
        law
        for key, law in keys.items()
        if law["expected"] == "verified" and key not in certificates
    ]
    print(
        f"No committed certificate source for {len(missing)} of "
        f"{sum(law['expected'] == 'verified' for law in laws)} "
        "expected-verified inventory laws."
    )


if __name__ == "__main__":
    main()
