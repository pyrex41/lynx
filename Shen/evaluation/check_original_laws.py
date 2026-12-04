"""Compare translated original laws with fresh host and native verdict evidence."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from runner import FRONTEND, REPO, checker_hashes, law_entries, read_json, sha


def load(path):
    return read_json(path.read_text())


def semantic(value):
    if isinstance(value, dict):
        omitted = {"span"}
        if value.get("kind") in {"cons", "tuple", "map", "bitstring"}:
            omitted.add("pooled")
        if value.get("kind") == "def":
            # The Lean renderer uses this annotation to elaborate recursion;
            # it does not change the translated computation.
            omitted.add("termination_suffix")
        return {key: semantic(item) for key, item in value.items() if key not in omitted}
    if isinstance(value, list):
        return [semantic(item) for item in value]
    return value


def translated_laws(files):
    request = {"version": "1.0", "files": files}
    definitions = {}
    for file in files:
        definitions[(file["module"],)] = semantic({
            key: value for key, value in file.items()
            if key not in {"file", "contents"}
        })
        pending = list(file["contents"])
        while pending:
            node = pending.pop()
            if node["kind"] == "mutual":
                pending.extend(node["defs"])
            elif node["kind"] == "def":
                key = file["module"], node["name"], len(node["params"])
                if key in definitions:
                    raise ValueError(f"duplicate translated definition: {key}")
                definitions[key] = semantic(node)
            elif node["kind"] != "theorem":
                key = file["module"], node["kind"]
                definitions.setdefault(key, []).append(semantic(node))
    for key, law in law_entries(request):
        header = {k: v for k, v in law.items() if k != "proof"}
        yield key, semantic(header), definitions


def evidence(root, pin, native):
    source_hashes = checker_hashes()
    frontend_hashes = {name: sha(REPO / name) for name in FRONTEND}
    for path in sorted(root.rglob("report.json")):
        report = load(path)
        if report.get("status") != "verified":
            continue
        if ("native_checker" in report) != native:
            raise ValueError(f"{path}: unexpected checker mode")
        if report.get("toolchain") != pin:
            raise ValueError(f"{path}: verification is from the wrong pin")
        if report.get("checker_source_sha256") != source_hashes:
            raise ValueError(f"{path}: checker source differs from the current checkout")
        if report.get("frontend_sha256") != frontend_hashes:
            raise ValueError(f"{path}: frontend source differs from the current checkout")
        request = path.with_name("request.json")
        if hashlib.sha256(request.read_bytes()).hexdigest() != report["request_sha256"]:
            raise ValueError(f"{path}: request hash mismatch")
        for name, digest in (("request.sexp", "transport_sha256"),
                             ("certificates.sexp", "certificates_sha256")):
            if sha(path.with_name(name)) != report[digest]:
                raise ValueError(f"{path}: {name} hash mismatch")
        laws = list(translated_laws(load(request)["files"]))
        expected = [
            {"module": module, "name": name, "arity": arity}
            for (module, name, arity), _, _ in laws
        ]
        if report.get("verdict") != {"status": "verified", "laws": expected}:
            raise ValueError(f"{path}: verdict does not cover the exact request")
        yield from laws


def index(rows):
    result = {}
    for key, header, definitions in rows:
        result.setdefault(key, []).append((header, definitions))
    return result


def same_translation(reference, candidate):
    expected_header, expected_defs = reference
    header, definitions = candidate
    # Compare the whole checked reference definition set. Additional
    # definitions may be needed solely to replay a Shen certificate.
    return header == expected_header and all(
        definitions.get(key) == value for key, value in expected_defs.items()
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("inventory", "reference", "host", "native"):
        parser.add_argument(f"--{arg}", required=True, type=Path)
    parser.add_argument("--otp", required=True, choices=("27", "29"))
    args = parser.parse_args()
    inventory = load(args.inventory)
    pin = next(x for x in inventory["pins"] if x["otp"].split(".")[0] == args.otp)

    def reference_rows():
        for path in sorted(args.reference.rglob("*.json")):
            capture = load(path)
            if capture["otp"] != pin["otp"] or capture["elixir"] != pin["elixir"]:
                raise ValueError(f"{path}: reference capture is from the wrong pin")
            yield from translated_laws(capture["files"])

    reference = index(reference_rows())
    host = index(evidence(args.host, pin, native=False))
    native = index(evidence(args.native, pin, native=True))
    rows = []
    for law in inventory["laws"]:
        key = law["module"] + ".laws", law["name"], law["arity"]
        originals = reference.get(key, [])
        if len(originals) > 1:
            raise ValueError(f"multiple reference captures for {key}")
        if law["expected"] == "translation_rejected":
            status = "negative_control_accepted" if host.get(key) or native.get(key) else "negative_control_pending"
        elif not originals:
            status = "reference_translation_missing"
        elif not any(same_translation(originals[0], h) for h in host.get(key, [])):
            status = "host_original_verdict_missing"
        elif not any(same_translation(originals[0], n) for n in native.get(key, [])):
            status = "native_original_verdict_missing"
        else:
            status = "verified"
        rows.append(dict(law, status=status))
    counts = {status: sum(row["status"] == status for row in rows)
              for status in sorted({row["status"] for row in rows})}
    print(json.dumps({"pin": pin, "reference": inventory["reference"], "counts": counts,
                      "laws": rows}, indent=2))
    return 0 if rows and counts == {"verified": len(rows)} else 1


if __name__ == "__main__":
    sys.exit(main())
