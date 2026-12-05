"""Compare original source translations with saved host and native verdict evidence."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from runner import FRONTEND, REPO, checker_hashes, json_data, law_entries, read_json, sha, sexp_data


def load(path):
    return read_json(path.read_text())


def reference_laws(root, pin, originals):
    for path in sorted(root.rglob("*.json")):
        capture = load(path)
        if any(capture[key] != value for key, value in pin.items()):
            raise ValueError(f"{path}: reference capture is from the wrong pin")
        for key, header, definitions in translated_laws(capture["files"]):
            law = originals.get(key)
            if law is None or any(capture[field] != law[field]
                                  for field in ("module", "group", "source_sha256")):
                raise ValueError(f"{path}: capture does not bind to the reference source for {key}")
            if ("reaches" in header) != (law["mode"] == "reaches"):
                raise ValueError(f"{path}: reference capture has the wrong law mode for {key}")
            yield key, header, definitions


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
        if (file["module"],) in definitions:
            raise ValueError(f"duplicate translated module: {file['module']}")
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


def evidence(root, pin, native, rejected=False):
    source_hashes = checker_hashes()
    frontend_hashes = {name: sha(REPO / name) for name in FRONTEND}
    for path in sorted(root.rglob("report.json")):
        report = load(path)
        if report.get("status") != ("rejected" if rejected else "verified"):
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
        program = load(request)
        if path.with_name("request.sexp").read_text() != json_data(program) + "\n":
            raise ValueError(f"{path}: transport does not encode the compared JSON request")
        laws = list(translated_laws(program["files"]))
        expected = [
            {"module": module, "name": name, "arity": arity}
            for (module, name, arity), _, _ in laws
        ]
        if load(path.with_name("verdict.json")) != report.get("verdict"):
            raise ValueError(f"{path}: verdict differs from report")
        if rejected:
            verdict = report.get("verdict", {})
            if verdict.get("status") != "rejected" or not isinstance(verdict.get("error"), str):
                raise ValueError(f"{path}: missing structured rejection")
            # A group rejection cannot identify which law failed.
            if len(laws) != 1:
                continue
            table = [[*key, law["proof"]["source"]] for key, law in law_entries(program)]
            if path.with_name("certificates.sexp").read_text() != sexp_data(table) + "\n":
                raise ValueError(f"{path}: certificate does not encode the compared proof")
        elif report.get("verdict") != {"status": "verified", "laws": expected}:
            raise ValueError(f"{path}: verdict does not cover the exact request")
        receipt = (report["transport_sha256"], report["certificates_sha256"])
        for key, header, definitions in laws:
            if rejected:
                yield key, header, definitions, receipt, verdict["error"], table[0][3]
            else:
                yield key, header, definitions, receipt


def index(rows):
    result = {}
    for key, *value in rows:
        result.setdefault(key, []).append(tuple(value))
    return result


def same_translation(reference, candidate):
    expected_header, expected_defs = reference
    header, definitions, *_ = candidate
    # Additional definitions can change call resolution. Keep rows with
    # extra proof dependencies open until their preservation is checked.
    return header == expected_header and definitions == expected_defs


def verdict_status(original, candidates, mode):
    if not candidates:
        return f"{mode}_original_verdict_missing"
    if not any(same_translation(original, candidate) for candidate in candidates):
        return f"{mode}_translation_differs"
    return None


def matched_pair(original, host, native):
    host_receipts = {row[2] for row in host if same_translation(original, row)}
    return any(row[2] in host_receipts and same_translation(original, row)
               for row in native)


def negative_control_status(law, key, originals, host, native, rejected_host, rejected_native):
    expected = law["expected"]
    if expected != "invalid_certificate_rejected" and (host or native):
        return "negative_control_accepted"
    if len(originals) != 1:
        return "negative_control_pending"
    module, name, arity = key
    if expected == "false_law_rejected":
        reason = f"certificate does not prove the original Lynx theorem: {module}.{name}/{arity}"
        matches = lambda error: error == reason
        certificate = "(normalize)"
    elif expected == "invalid_certificate_rejected":
        matches = lambda error: error.startswith("syntax error here:")
        certificate = "(normalize"
    else:
        # Generic rejection does not establish deadlock or translation semantics.
        return "negative_control_pending"
    original = originals[0]
    receipts = {row[2] for row in rejected_host
                if same_translation(original, row) and matches(row[3]) and row[4] == certificate}
    if any(row[2] in receipts and same_translation(original, row) and matches(row[3]) and row[4] == certificate
           for row in rejected_native):
        return "negative_control_verified"
    return "negative_control_pending"


LAW_APIS = {
    ("Elixir.IntegerProofsTest.laws", "signed_division_contract", 2): "Integer.ceil_div/2",
    ("Elixir.IntegerProofsTest.laws", "zero_divisor_raises_badarith", 1): "Integer.ceil_div/2",
    ("Elixir.IntegerProofsTest.laws", "popcount_total_and_bounded", 1): "Integer.popcount/1",
    ("Elixir.RandProofsTest.laws", "shuffle_permutes", 4): ":rand.shuffle_s/2",
    ("Elixir.RandProofsTest.laws", "shuffle_short_consumes_nothing", 3): ":rand.shuffle_s/2",
}

API_REFERENCE = "c17d7f8dffcd1dba5baf62c1262352f0383d1796"
API_SOURCE_DIGESTS = {
    # Reference-source digests, not the backend-adapted example's digest.
    "examples/elixir/integer.exs": "edc532deb4abb9510ee3154cb229fb926e7cf9695b3d6909bff085c593acbec7",
    "examples/otp/rand.exs": "3f6f0e42c309217c8bd1335884eb51d3fc3c3c478a835d4748c9a1dce881fd85",
}


def unavailable_apis(path, pin):
    if path is None:
        return set()
    lines = path.read_text().splitlines()
    if lines[:2] != [f"otp={pin['otp']}", f"elixir={pin['elixir']}"]:
        raise ValueError(f"{path}: API probe from wrong pin")
    result = set()
    for api in set(LAW_APIS.values()):
        unavailable = f"{api} exported=false call=undefined"
        available = f"{api} exported=true call=returned"
        if lines.count(unavailable) + lines.count(available) != 1:
            raise ValueError(f"{path}: incomplete or ambiguous API observation for {api}")
        if unavailable in lines:
            result.add(api)
    return result


def translation_control_verified(root, law, pin):
    if (law["module"], law["name"], law["arity"]) != (
        "Elixir.FailedTranslationTest", "load_nif_succeeds", 0
    ):
        return False
    receipt = load(root / "translation-rejection.json")
    log = root / "translation.log"
    if receipt != {
        "pin": pin,
        "source_sha256": law["source_sha256"],
        "frontend_sha256": {name: sha(REPO / name) for name in [*FRONTEND, "lib/lynx/case.ex"]},
        "exit": 2,
        "capture_count": 0,
        "log_sha256": sha(log),
    }:
        return False
    text = log.read_text()
    return (
        sha(REPO / law["file"]) == law["source_sha256"]
        and "** (CompileError) examples/errors/failed_translation.exs:12: unsupported Core expression:" in text
        and "primop 'nif_start'" in text
        and "Lynx.Translation.translate/3" in text
        and ("1 laws, 1 failure" in text or "Result: 0/1 passed\nFailed: 1 laws" in text)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("inventory", "reference", "host", "native"):
        parser.add_argument(f"--{arg}", required=True, type=Path)
    parser.add_argument("--otp", required=True, choices=("27", "29"))
    parser.add_argument("--availability", type=Path,
                        help="output from runtime_availability.exs on the corresponding pin")
    parser.add_argument("--translation-control", type=Path,
                        help="directory containing a failed-translation frontend receipt")
    args = parser.parse_args()
    inventory = load(args.inventory)
    pin = next(x for x in inventory["pins"] if x["otp"].split(".")[0] == args.otp)
    original_ids = {
        (law["module"] + ".laws", law["name"], law["arity"]): law
        for law in inventory["laws"]
    }

    reference = index(reference_laws(args.reference, pin, original_ids))
    host = index(evidence(args.host, pin, native=False))
    native = index(evidence(args.native, pin, native=True))
    rejected_host = index(evidence(args.host, pin, native=False, rejected=True))
    rejected_native = index(evidence(args.native, pin, native=True, rejected=True))
    unavailable = unavailable_apis(args.availability, pin)
    rows = []
    for law in inventory["laws"]:
        key = law["module"] + ".laws", law["name"], law["arity"]
        originals = reference.get(key, [])
        if len(originals) > 1:
            raise ValueError(f"multiple reference captures for {key}")
        if law["expected"] != "verified":
            status = negative_control_status(
                law, key, originals, host.get(key, []), native.get(key, []),
                rejected_host.get(key, []), rejected_native.get(key, []))
            if (status == "negative_control_pending" and not originals
                    and law["expected"] == "translation_rejected"
                    and args.translation_control
                    and translation_control_verified(args.translation_control, law, pin)):
                status = "negative_control_verified"
        elif not originals:
            api = LAW_APIS.get(key)
            status = ("api_unavailable" if api in unavailable and inventory["reference"] == API_REFERENCE
                      and law["source_sha256"] == API_SOURCE_DIGESTS.get(law["file"])
                      else "reference_translation_missing")
        else:
            original = originals[0]
            host_rows = host.get(key, [])
            native_rows = native.get(key, [])
            status = verdict_status(original, host_rows, "host") or verdict_status(
                original, native_rows, "native"
            )
            if status is None:
                status = ("verified" if matched_pair(original, host_rows, native_rows)
                          else "host_native_inputs_differ")
        rows.append(dict(law, status=status))
    counts = {status: sum(row["status"] == status for row in rows)
              for status in sorted({row["status"] for row in rows})}
    print(json.dumps({"pin": pin, "reference": inventory["reference"], "counts": counts,
                      "laws": rows}, indent=2))
    return 0 if rows and all(row["status"] in {"verified", "negative_control_verified", "api_unavailable"}
                             for row in rows) else 1


if __name__ == "__main__":
    sys.exit(main())
