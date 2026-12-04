"""Run existing Shen certificates against exact reference translations."""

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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("inventory", "reference", "certificates", "out", "checker"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--otp", choices=("27", "29"), required=True)
    args = parser.parse_args()
    inventory = load(args.inventory)
    pin = next(p for p in inventory["pins"] if p["otp"].split(".")[0] == args.otp)
    originals = {(l["module"] + ".laws", l["name"], l["arity"]): l
                 for l in inventory["laws"]}
    # Validate the capture before attaching any certificate.
    list(reference_laws(args.reference, pin, originals))
    certificates = load(args.certificates)
    if args.out.exists():
        parser.error("--out must be a new directory")
    args.out.mkdir(parents=True)
    os.environ.pop("LYNX_SHEN_CHECKER", None)
    results = {}
    for path in sorted(args.reference.rglob("*.json")):
        capture = load(path)
        for file in capture["files"]:
            for law in file["contents"]:
                if law["kind"] != "theorem":
                    continue
                name = f'{file["module"]}.{law["name"]}/{len(law["params"])}'
                if name not in certificates:
                    continue
                if name in results:
                    raise ValueError(f"duplicate reference translation for {name}")
                selected = {"version": "1.0", "files": [], "toolchain": pin}
                source = certificates[name]
                if not isinstance(source, str) or not source.strip():
                    raise ValueError(f"missing proof source for {name}")
                for item in capture["files"]:
                    nodes = [node for node in item["contents"] if node["kind"] != "theorem"]
                    if item is file:
                        nodes.append(dict(law, proof={"source": source, "indentation": 0}))
                    selected["files"].append(checker_input(dict(item, contents=nodes)))
                results[name] = {}
                for mode, checker in (("host", None), ("native", args.checker)):
                    directory = args.out / mode / name.replace("/", "-")
                    try:
                        _, report = verify(selected, out=directory, checker=checker)
                        results[name][mode] = (
                            report["status"] if report["status"] == "verified"
                            else report["verdict"].get("error", report["status"])
                        )
                    except BackendError as error:
                        results[name][mode] = str(error)
    print(json.dumps(results, indent=2))
    return 0 if set(results) == set(certificates) and results and all(
        row == {"host": "verified", "native": "verified"} for row in results.values()
    ) else 1


if __name__ == "__main__":
    raise SystemExit(main())
