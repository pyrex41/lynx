#!/usr/bin/env python3
"""Shen backend for the existing Lynx JSON protocol.

The Python layer only transports data, invokes Shen and formats diagnostics.
The Shen runtime and kernel validate declarations and check every certificate.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
LOCK = json.loads((ROOT / "toolchains.json").read_text())
REPLAY_SOURCES = (
    "concurrent.shen",
    "single_root_probe.shen",
    "deadlock_lower.shen",
    "field_helper_entries.shen",
    "field_helper_get-list.shen",
    "field_helper_get.shen",
    "field_helper_keys-ok.shen",
    "field_helper_fields.shen",
    "single_root_replay_generated.shen",
    "single_root_replay_pick.shen",
    "single_root_replay_decision.shen",
    "single_root_replay_decrement.shen",
    "single_root_replay_atom_goal.shen",
    "single_root_replay_self.shen",
    "single_root_replay_send.shen",
    "single_root_replay_handle.shen",
    "single_root_replay_select.shen",
    "single_root_replay_keep.shen",
    "single_root_replay_received.shen",
    "single_root_replay_receive.shen",
    "single_root_replay_return.shen",
    "single_root_replay_steps.shen",
    "single_root_replay.shen",
    "step_decoder_event.shen",
    "step_decoder_index.shen",
    "step_decoder_step.shen",
    "step_decoder_step-values.shen",
    *(f"replay_driver_{index}.shen" for index in range(10)),
)
MODULES = ["codec.shen", "runtime.shen", "numeric.shen", "terms.shen",
           "logic.shen", "control.shen", "sequential.shen", "return_judgment.shen", "kernel.shen",
           *REPLAY_SOURCES, "reaches.shen", "spawn_certificate.shen",
           "dictionary_certificate.shen", "sort_certificate.shen", "sort_pipeline.shen", "driver.shen"]
FRONTEND = ["src/lynx_core_to_leanj.erl", "lib/lynx/translation.ex", "lib/lynx/bytecode.ex"]


class BackendError(RuntimeError):
    pass


class FloatLexeme(str):
    pass


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise BackendError(f"duplicate JSON field: {key}")
        result[key] = value
    return result


def read_json(text):
    def no_constant(value):
        raise BackendError(f"non-JSON numeric constant: {value}")
    return json.loads(text, object_pairs_hook=unique_object,
                      parse_float=FloatLexeme, parse_constant=no_constant)


def codes(text):
    if any(0xD800 <= ord(char) <= 0xDFFF for char in text):
        raise BackendError("unpaired Unicode surrogate in JSON string")
    return "(" + " ".join(str(byte) for byte in text.encode("utf-8")) + ")"


def string_data(text):
    return "(jb " + codes(text) + ")"


def json_data(value):
    """Lossless tagged JSON data; arbitrary integers never pass through float."""
    if value is None:
        return "jnull"
    if value is True:
        return "jtrue"
    if value is False:
        return "jfalse"
    if isinstance(value, FloatLexeme):
        return "(jf " + string_data(value) + ")"
    if isinstance(value, int):
        return "(ji " + string_data(str(value)) + ")"
    if isinstance(value, str):
        return string_data(value)
    if isinstance(value, list):
        return "(ja (" + " ".join(map(json_data, value)) + "))"
    if isinstance(value, dict):
        return "(jo (" + " ".join("(" + string_data(k) + " " + json_data(v) + ")"
                                    for k, v in value.items()) + "))"
    raise BackendError("unsupported JSON data")


def sexp_data(value):
    if isinstance(value, str):
        return string_data(value)
    if isinstance(value, int) and not isinstance(value, bool):
        return str(value)
    if isinstance(value, list):
        return "(" + " ".join(map(sexp_data, value)) + ")"
    raise BackendError("invalid certificate table transport")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def checker_hashes():
    return {name: sha(ROOT / "shen" / name) for name in MODULES}


def run(argv, *, cwd=REPO, data=None, env=None, timeout=120, log=None):
    try:
        result = subprocess.run([str(arg) for arg in argv], cwd=cwd, input=data,
                                text=True, errors="replace", env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise BackendError(str(error)) from error
    if log:
        Path(log).write_text(result.stdout + result.stderr)
    if result.returncode:
        raise BackendError(f"{Path(str(argv[0])).name} exited {result.returncode}: " +
                           (result.stdout + result.stderr)[-4000:])
    return result.stdout


def host():
    path = Path(os.environ.get("LYNX_SHEN_HOST", os.environ.get("ERLANG_SHEN_HOST",
                     ROOT / ".tools/shen-jit/build/shen-jit"))).resolve()
    if not path.is_file() or not os.access(path, os.X_OK):
        raise BackendError("Missing Shen/JIT. Run python3 Shen/scripts/bootstrap.py")
    return path


def host_command():
    command = [host(), "eval", "-q"]
    for name in MODULES:
        command += ["-l", ROOT / "shen" / name]
    if os.environ.get("LYNX_SHEN_EXPLAIN") == "1":
        # Shen cannot read the environment; the explanation trace is opt-in and goes to stderr.
        command += ["-e", "(set *lynx-explain* true)"]
    return command + ["-e", "(sd.main)"]


def output_directory(path):
    path = Path(path).resolve()
    if path == REPO or path in REPO.parents or path == ROOT:
        raise BackendError("Output must not be the project directory or one of its ancestors")
    marker = path / ".lynx-shen-output"
    if path.exists() and any(path.iterdir()) and not marker.is_file():
        raise BackendError("Refusing to overwrite an unowned output directory: " + str(path))
    if marker.exists() and marker.read_text() != "lynx-shen-v1\n":
        raise BackendError("Unexpected output-directory marker")
    path.mkdir(parents=True, exist_ok=True)
    marker.write_text("lynx-shen-v1\n")
    for name in ("verdict.json", "report.json"):
        (path / name).unlink(missing_ok=True)
    return path


def law_entries(request):
    if not isinstance(request, dict) or request.get("version") != "1.0":
        raise BackendError("Unsupported Lynx protocol version")
    allowed = {"version", "command", "files", "options", "debug_dir"}
    if set(request) - allowed or request.get("command", "verify") != "verify":
        raise BackendError("Unsupported Lynx request field or command")
    if request.get("options", {}) != {}:
        raise BackendError("Lean options are not supported by the Shen backend")
    files = request.get("files")
    if not isinstance(files, list) or not files:
        raise BackendError("Expected nonempty translated files")
    laws, seen_modules, seen_laws = [], set(), set()
    for file in files:
        if not isinstance(file, dict) or not isinstance(file.get("module"), str):
            raise BackendError("Malformed translated module")
        module = file["module"]
        if module in seen_modules:
            raise BackendError("Duplicate translated module")
        seen_modules.add(module)
        if not isinstance(file.get("contents"), list):
            raise BackendError("Module contents must be declarations")
        for declaration in file["contents"]:
            if not isinstance(declaration, dict):
                raise BackendError("Malformed declaration")
            if declaration.get("kind") != "theorem":
                continue
            name, params = declaration.get("name"), declaration.get("params")
            if not isinstance(name, str) or not isinstance(params, list) or any(not isinstance(p, str) for p in params):
                raise BackendError("Malformed law name or parameters")
            key = (module, name, len(params))
            if key in seen_laws:
                raise BackendError("Duplicate law")
            seen_laws.add(key)
            laws.append((key, declaration))
    if not laws:
        raise BackendError("No laws in the request")
    return laws


def standard_reports(request, verdict, elapsed):
    okay = verdict.get("status") == "verified"
    reports = []
    for file in request["files"]:
        laws = [item for item in file["contents"] if item.get("kind") == "theorem"]
        reports.append({
            "status": "ok" if okay else "error", "file": file.get("file", "<lynx-json>"),
            "module": file["module"], "time_ms": elapsed, "cached": False,
            "theorems": [{"name": law["name"] + "/" + str(len(law["params"])), "time_ms": elapsed}
                         for law in laws] if okay else [],
            "diagnostics": [] if okay else [{"file": file.get("file", "<lynx-json>"),
                "module": file["module"], "declaration": None, "severity": "error",
                "message": verdict.get("error", "Shen rejected the certificate")}]
        })
    return reports


def law_semantics(laws):
    if any("reaches" in law for _, law in laws):
        return "if requires returns true, one execution of the original reaches helper terminates with true"
    if any(isinstance(helper, dict) and helper.get("purity") == "concurrent"
           for helper in (law.get("ensures") for _, law in laws)):
        return "if requires returns true, every execution of the original expects helper terminates with true"
    return "for all Erlang terms, requires returns true implies ensures returns true"


def verify(request, *, proofs=None, checker=None, out=None, timeout=120):
    toolchain = None
    if isinstance(request, dict) and "toolchain" in request:
        request = dict(request)
        toolchain = request.pop("toolchain")
        if (not isinstance(toolchain, dict) or set(toolchain) != {"otp", "elixir"}
                or not all(isinstance(value, str) for value in toolchain.values())):
            raise BackendError("Malformed frontend toolchain metadata")
    laws = law_entries(request)
    checker = checker or os.environ.get("LYNX_SHEN_CHECKER")
    if out is None and request.get("debug_dir"):
        out = request["debug_dir"]
    with tempfile.TemporaryDirectory(prefix="lynx-shen-") as temporary:
        directory = output_directory(out) if out else Path(temporary)
        record = {"schema": 1, "status": "running", "backend": "shen",
                  "profile": LOCK["profile"], "upstream_commit": LOCK["lynx"]["commit"],
                  "checker_source_sha256": checker_hashes(),
                  "frontend_sha256": {name: sha(REPO / name) for name in FRONTEND},
                  "law_semantics": law_semantics(laws),
                  "trusted": ["upstream Lynx translator", "JSON transport", "ported Shen runtime",
                              "Shen certificate checker", "Shen runtime and native build toolchain"],
                  "soundness_metatheorem": "not mechanically proved"}
        if toolchain is not None:
            record["toolchain"] = toolchain

        def save():
            (directory / "report.json").write_text(json.dumps(record, indent=2, ensure_ascii=True) + "\n")
        save()
        try:
            (directory / "request.json").write_text(json.dumps(request, ensure_ascii=True, indent=2) + "\n")
            program_path = directory / "request.sexp"
            program_path.write_text(json_data(request) + "\n")
            proof_path = directory / "certificates.sexp"
            if proofs:
                source = Path(proofs).resolve()
                if source != proof_path.resolve():
                    shutil.copy2(source, proof_path)
                record["proof_source"] = str(source)
            else:
                table = []
                for (module, name, arity), declaration in laws:
                    proof = declaration.get("proof", {}).get("source")
                    if not isinstance(proof, str) or not proof.strip():
                        raise BackendError("Each law needs an inert Shen certificate in proof.source")
                    table.append([module, name, arity, proof])
                proof_path.write_text(sexp_data(table) + "\n")
                record["proof_source"] = "Lynx theorem proof.source fields"
            inputs_before = [sha(program_path), sha(proof_path)]
            if checker:
                binary = Path(checker).resolve()
                metadata = json.loads(binary.with_name("checker.json").read_text())
                if metadata["binary_sha256"] != sha(binary) or metadata["checker_source_sha256"] != checker_hashes():
                    raise BackendError("Native checker metadata is stale; rebuild the checker")
                command = [binary]
                record["native_checker"] = metadata
            else:
                command = host_command()
                version = run([host(), "--version"]).strip()
                if not version.startswith(LOCK["shen_jit"]["kernel"] + " "):
                    raise BackendError("Shen kernel version differs from toolchains.json")
                record["shen_version"] = version
            start = time.monotonic()
            output = run(command, data=f"(request {codes(str(program_path))} {codes(str(proof_path))})\n",
                         timeout=timeout, log=directory / "checker.log")
            elapsed = round((time.monotonic() - start) * 1000)
            verdict = read_json(output)
            if not isinstance(verdict, dict) or verdict.get("status") not in {"verified", "rejected"}:
                raise BackendError("Checker returned no structured verdict")
            if verdict["status"] == "verified":
                expected = [{"module": module, "name": name, "arity": arity} for (module, name, arity), _ in laws]
                if verdict.get("laws") != expected:
                    raise BackendError("Checker verdict does not cover exactly the original Lynx laws")
            if [sha(program_path), sha(proof_path)] != inputs_before or checker_hashes() != record["checker_source_sha256"]:
                raise BackendError("Proof inputs or checker sources changed during verification")
            record.update(status="verified" if verdict["status"] == "verified" else "rejected",
                          verdict=verdict, elapsed_ms=elapsed,
                          request_sha256=sha(directory / "request.json"),
                          transport_sha256=inputs_before[0], certificates_sha256=inputs_before[1],
                          declarations=sum(len(file["contents"]) for file in request["files"]))
            (directory / "verdict.json").write_text(json.dumps(verdict, indent=2) + "\n")
            save()
            return standard_reports(request, verdict, elapsed), record
        except Exception as error:
            record.update(status="failed", error=str(error))
            save()
            raise


def quoted(path):
    value = str(path)
    if any(char in value for char in '\x00\n\r"'):
        raise BackendError("Build paths containing quote, newline or NUL are unsupported")
    return '"' + value + '"'


def build_checker(out=None):
    directory = output_directory(out or ROOT / "build/checker")
    sources = checker_hashes()
    ygg = Path(os.environ.get("LYNX_SHEN_YGGDRASIL", ROOT / ".tools/yggdrasil")).resolve()
    revision = run(["git", "rev-parse", "HEAD"], cwd=ygg).strip()
    if revision != LOCK["yggdrasil"]["commit"]:
        raise BackendError("Yggdrasil revision differs from toolchains.json")
    run(["git", "diff", "--exit-code", "HEAD", "--", "yggdrasil.shen", "builders", "KLambda", "Primitives"], cwd=ygg)
    inputs = directory / "inputs"
    inputs.mkdir(exist_ok=True)
    staged = []
    for name in MODULES:
        target = inputs / ("lynx_shen_" + name)
        shutil.copy2(ROOT / "shen" / name, target)
        staged.append(target)
    wrapper = directory / "checker.shen"
    wrapper.write_text("\n".join(f"(load {quoted(path)})" for path in staged) + "\n(sd.main)\n")
    sliced = directory / "slice"
    sliced.mkdir(exist_ok=True)
    print("Shaking the Shen backend with Yggdrasil...", flush=True)
    run([host(), "eval", "-q", "-l", "yggdrasil.shen", "-e",
         f"(yggdrasil.shake [{quoted(wrapper)}] {quoted(sliced)})"], cwd=ygg,
        timeout=300, log=directory / "shake.log")
    manifest_path = sliced / "yggdrasil.manifest.txt"
    manifest = manifest_path.read_text()
    fields = [line.split("=", 1) for line in manifest.splitlines() if "=" in line]
    users = [value for key, value in fields if key == "user"]
    if ("manifest-version=4\n" not in manifest or "kernel.kl" in users
            or len(users) != len(set(users)) or "needs-eval=false\n" not in manifest
            or "cannot-reach=eval\n" not in manifest):
        raise BackendError("Unexpected or evaluation-capable checker slice")
    binary = directory / "lynx-shen-checker"
    environment = os.environ.copy()
    environment["SHEN_JIT"] = str(host().parent.parent)
    run(["bash", ygg / "builders/jit/build.sh", sliced, binary], cwd=ygg, env=environment,
        timeout=300, log=directory / "build.log")
    if sources != checker_hashes():
        raise BackendError("Checker sources changed during native build")
    metadata = {"schema": 1, "backend": "shen", "profile": LOCK["profile"],
        "upstream_commit": LOCK["lynx"]["commit"], "yggdrasil_commit": revision,
        "shen_version": run([host(), "--version"]).strip(),
        "checker_source_sha256": sources, "binary_sha256": sha(binary),
        "binary_bytes": binary.stat().st_size,
        "kernel_definitions": len(re.findall(r"(?m)^\(defun\s", (sliced / "kernel.kl").read_text())),
        "kl_sha256": {path.name: sha(path) for path in sorted(sliced.glob("*.kl"))},
        "manifest_sha256": sha(manifest_path), "needs_eval": False, "cannot_reach_eval": True}
    (directory / "checker.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(f"Built {binary}: {metadata['binary_bytes']:,} bytes; {metadata['kernel_definitions']} retained kernel definitions")
    return metadata


def serve():
    for line in sys.stdin:
        if not line.strip():
            continue
        try:
            request = read_json(line)
            reports, _ = verify(request)
            for report in reports:
                print(json.dumps(report, ensure_ascii=True), flush=True)
            print('{"status":"done"}', flush=True)
        except Exception as error:
            print(json.dumps({"status": "failure", "message": str(error)}, ensure_ascii=True), flush=True)
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stdio", action="store_true", help="Serve the existing Lynx runner protocol")
    commands = parser.add_subparsers(dest="command")
    fixture = commands.add_parser("fixture", help="Check original Lynx JSON with Shen certificates")
    fixture.add_argument("input")
    fixture.add_argument("--proofs", help="Certificate table override for proof.source fields")
    fixture.add_argument("--checker")
    fixture.add_argument("--out", default=str(ROOT / "build/fixture"))
    fixture.add_argument("--timeout", type=int, default=120)
    native = commands.add_parser("build-checker")
    native.add_argument("--out")
    args = parser.parse_args(argv)
    try:
        if args.stdio:
            return serve()
        if args.command == "build-checker":
            build_checker(args.out)
            return 0
        if args.command == "fixture":
            request = read_json(Path(args.input).read_text())
            reports, record = verify(request, proofs=args.proofs, checker=args.checker,
                                     out=args.out, timeout=args.timeout)
            if record["status"] == "verified":
                print(f"Shen verified {len(record['verdict']['laws'])} original Lynx laws.")
                print(f"Report: {Path(args.out).resolve() / 'report.json'}")
                return 0
            print("Shen rejected: " + record["verdict"].get("error", "unknown rule"), file=sys.stderr)
            return 1
        parser.error("choose fixture, build-checker, or --stdio")
    except Exception as error:
        print("lynx-shen: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
