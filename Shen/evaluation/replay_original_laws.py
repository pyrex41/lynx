"""Run existing Shen certificates against exact reference translations.

Acceptance certificates must verify on host and native. The optional
``--rejections`` map replays certificates that must *fail*, which is how the
negative-control rows in the inventory get their receipts.
"""

import argparse
import json
import os
from pathlib import Path

from check_original_laws import load, reference_laws
from runner import BackendError, verify


def checker_input(value):
    """Remove annotations used exclusively by the Lean renderer."""
    if isinstance(value, dict):
        drop = {
            "def": "termination_suffix",
            "cons": "pooled",
            "tuple": "pooled",
            "map": "pooled",
            "bitstring": "pooled",
        }.get(value.get("kind"))
        return {key: checker_input(item) for key, item in value.items() if key != drop}
    if isinstance(value, list):
        return [checker_input(item) for item in value]
    return value


def build_request(capture, file, law, source, pin):
    """Attach one certificate to the exact captured translation of one law."""
    selected = {"version": "1.0", "files": [], "toolchain": pin}
    for item in capture["files"]:
        nodes = [node for node in item["contents"] if node["kind"] != "theorem"]
        if item is file:
            nodes.append(dict(law, proof={"source": source, "indentation": 0}))
        selected["files"].append(checker_input(dict(item, contents=nodes)))
    return selected


def replay(selected, name, out, checker, want):
    """Run one request on host and native; return {mode: observed outcome}."""
    outcome = {}
    for mode, binary in (("host", None), ("native", checker)):
        directory = out / mode / f"{name.replace('/', '-')}-{want}"
        try:
            _, report = verify(selected, out=directory, checker=binary)
            if report["status"] == want:
                outcome[mode] = want
            else:
                outcome[mode] = report.get("verdict", {}).get("error", report["status"])
        except BackendError as error:
            outcome[mode] = str(error)
    return outcome


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("inventory", "reference", "certificates", "out", "checker"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--rejections", type=Path,
                        help="JSON map of law key to a certificate that must be rejected")
    parser.add_argument("--otp", choices=("27", "29"), required=True)
    args = parser.parse_args()
    inventory = load(args.inventory)
    pin = next(p for p in inventory["pins"] if p["otp"].split(".")[0] == args.otp)
    originals = {(l["module"] + ".laws", l["name"], l["arity"]): l
                 for l in inventory["laws"]}
    # Validate the capture before attaching any certificate.
    list(reference_laws(args.reference, pin, originals))

    certificates = load(args.certificates)
    rejections = load(args.rejections) if args.rejections else {}
    overlap = set(certificates) & set(rejections)
    if overlap:
        parser.error(f"law scheduled as both accepted and rejected: {sorted(overlap)}")

    # Index every captured law so a requested name that is absent fails closed
    # instead of silently shrinking the run.
    found = {}
    for path in sorted(args.reference.rglob("*.json")):
        capture = load(path)
        for file in capture["files"]:
            for law in file["contents"]:
                if law["kind"] != "theorem":
                    continue
                name = f'{file["module"]}.{law["name"]}/{len(law["params"])}'
                if name not in certificates and name not in rejections:
                    continue
                if name in found:
                    raise ValueError(f"duplicate reference translation for {name}")
                found[name] = (capture, file, law)

    requested = set(certificates) | set(rejections)
    absent = requested - set(found)
    if absent:
        parser.error(f"no reference capture for {sorted(absent)}")

    if args.out.exists():
        parser.error("--out must be a new directory")
    args.out.mkdir(parents=True)
    os.environ.pop("LYNX_SHEN_CHECKER", None)

    results = {}
    for name in sorted(requested):
        capture, file, law = found[name]
        source = (certificates if name in certificates else rejections)[name]
        if not isinstance(source, str) or not source.strip():
            raise ValueError(f"missing proof source for {name}")
        selected = build_request(capture, file, law, source, pin)
        want = "verified" if name in certificates else "rejected"
        results[name] = replay(selected, name, args.out, args.checker, want)

    print(json.dumps(results, indent=2))
    accepted = {name: row for name, row in results.items() if name in certificates}
    rejected = {name: row for name, row in results.items() if name in rejections}
    return 0 if results and all(
        row == {"host": "verified", "native": "verified"} for row in accepted.values()
    ) and all(
        row == {"host": "rejected", "native": "rejected"} for row in rejected.values()
    ) else 1


if __name__ == "__main__":
    raise SystemExit(main())
