"""Fresh single-law candidate probe, separate from production verification."""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_self_kill_exact_transport as transport

ROOT = transport.ROOT
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
YGGDRASIL = Path(os.environ.get("LYNX_SHEN_YGGDRASIL", ROOT / "Shen/.tools/yggdrasil")).resolve()
FIXTURE = ROOT / "Shen/tests/fixtures/self_kill_single_request.json"
CERT = '[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs 2 64]]]'


class SingleLawSourceAudit(unittest.TestCase):
    """Executable linkage checks; these are not a proof about the Shen reader."""

    @unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to pinned Shen/JIT")
    def test_pinned_generated_reader_branches(self):
        generated = HOST.resolve().parent.parent / "generated/stage0/reader.forms"
        if not generated.is_file():
            self.skipTest("pinned Shen/JIT source tree is needed for the generated reader audit")
        source = generated.read_bytes()
        self.assertEqual(hashlib.sha256(source).hexdigest(),
                         "97cbf96272418d67f998b7115950ba876597d6827d644cf09b26c30e6c67a47d")
        sequence, = (line for line in source.splitlines(keepends=True)
                     if line.startswith(b"(defun shen.<s-exprs> "))
        self.assertEqual((FIXTURE.parent / "pinned_reader_sequence.kl.txt").read_bytes(), sequence)
        unprocessed, = (line for line in source.splitlines(keepends=True)
                        if line.startswith(b"(defun read-from-string-unprocessed "))
        self.assertEqual((FIXTURE.parent / "pinned_reader_unprocessed.kl.txt").read_bytes(), unprocessed)
        yacc = generated.with_name("yacc.forms").read_bytes()
        self.assertEqual(hashlib.sha256(yacc).hexdigest(),
                         "9c73f4c4f79cbb08ca93d8a95ff6ddf0d6135f0b20de8a333b7712baa8098313")
        self.assertIn(b"(defun shen.partial-parse-failure? (V127) (cons? (shen.in-> V127)))",
                      yacc.splitlines())
        compile_body, = (line for line in yacc.splitlines(keepends=True)
                         if line.startswith(b"(defun compile "))
        self.assertEqual((FIXTURE.parent / "pinned_reader_compile.kl.txt").read_bytes(), compile_body)
        overrides = generated.with_name("shen-jit.forms").read_bytes()
        conversion = [
            line for line in overrides.splitlines(keepends=True)
            if line.startswith((b"(defun shen.str->bytes ", b"(defun shen-jit.buffer->list "))
        ]
        self.assertEqual(len(conversion), 2)
        self.assertEqual((FIXTURE.parent / "pinned_reader_conversion.kl.txt").read_bytes(),
                         b"".join(conversion))
        # Check the exact bodies imported by the Lean evaluator, across the
        # reader, YACC support, and the Shen/JIT overrides.
        helper_names = {
            b"shen.<s-exprs1>", b"shen.<s-exprs2>", b"shen.<lrb>", b"shen.<rrb>",
            b"shen.<lsb>", b"shen.<lcurly>", b"shen.<rcurly>", b"shen.<bar>",
            b"shen.<semicolon>", b"shen.<colon>", b"shen.<comma>", b"shen.<equal>",
            b"shen.hds=?", b"shen.parse-failure?", b"shen.parse-failure",
            b"shen.comb", b"shen.in->", b"shen.<-out", b"<e>", b"shen.<comment>",
        }
        helpers = [
            line for forms in (source, yacc, overrides) for line in forms.splitlines(keepends=True)
            if line.startswith(b"(defun ") and line.split(b" ", 2)[1] in helper_names
        ]
        self.assertEqual(len(helpers), len(helper_names))
        for forms, names in (
            (overrides, (b"shen.<whitespaces>", b"shen.<atom>", b"shen-jit.number-start?")),
            (source, (b"shen.add-sexpr",)),
        ):
            helpers.extend(line for line in forms.splitlines(keepends=True)
                           if line.startswith(b"(defun ") and line.split(b" ", 2)[1] in names)
        self.assertEqual(len(helpers), len(helper_names) + 4)
        leaf_names = {
            b"shen.<sym>", b"shen.<alpha>", b"shen.alpha?", b"shen.lowercase?",
            b"shen.<alphanums>", b"shen-jit.digits", b"shen-jit.horner",
            b"shen.compute-integer", b"shen.<digits>", b"shen.<number>",
            b"shen.<e-number>", b"shen.<float>", b"shen.<minus>", b"shen.<plus>",
            b"shen.byte->digit", b"shen.<integer>", b"shen.<stop>", b"shen.<lowE>",
            b"shen.digit?",
        }
        helpers.extend(line for forms in (source, overrides) for line in forms.splitlines(keepends=True)
                       if line.startswith(b"(defun ") and line.split(b" ", 2)[1] in leaf_names)
        self.assertEqual(len(helpers), len(helper_names) + 4 + len(leaf_names))
        partial_failure, = (line for line in yacc.splitlines(keepends=True)
                            if line.startswith(b"(defun shen.partial-parse-failure? "))
        helpers.append(partial_failure)
        self.assertEqual((FIXTURE.parent / "pinned_reader_helpers.kl.txt").read_bytes(),
                         b"".join(helpers))
        self.assertEqual(hashlib.sha256(overrides).hexdigest(),
                         "eeea0ec8083c85e768c520d34305d81f9fd6687457a121fde9f11612b1a20839")
        self.assertIn(
            b"(defun shen-jit.horner (Digits N) (if (= () Digits) N "
            b"(shen-jit.horner (tl Digits) (+ (* N 10) (hd Digits)))))",
            overrides.splitlines(),
        )
        atom, = (line for line in overrides.splitlines() if line.startswith(b"(defun shen.<atom> "))
        self.assertRegex(atom, rb"shen\.<str>.*shen-jit\.number-start\?.*shen\.<number>.*shen\.<sym>")
        self.assertIn(b"(defun <e> (V395) (cons V395 (cons () ())))", yacc.splitlines())
        self.assertIn(
            b"(defun shen.whitespace? (V3143) (cond ((= 32 V3143) true) "
            b"((= 13 V3143) true) ((= 10 V3143) true) ((= 9 V3143) true) (true false)))",
            source.splitlines(),
        )
        for name, lower, upper in ((b"lowercase", 97, 122), (b"digit", 48, 57)):
            definition, = (line for line in source.splitlines()
                           if line.startswith(b"(defun shen." + name + b"? "))
            self.assertRegex(definition, rb"\(and \(>= V\d+ %d\) \(<= V\d+ %d\)\)" % (lower, upper))
        actions = (FIXTURE.parent / "pinned_reader_list_actions.txt").read_bytes().splitlines()
        for name, selected in ((b"shen.<s-exprs>", actions[:2]),
                               (b"shen.cons-form", actions[2:4]),
                               (b"shen.add-sexpr", actions[4:])):
            definition, = (line for line in source.splitlines()
                           if line.startswith(b"(defun " + name + b" "))
            offsets = [definition.index(action) for action in selected]
            self.assertEqual(offsets, sorted(offsets))
            for action in selected:
                self.assertEqual(definition.count(action), 1)

        for name, byte in ((b"shen.<lrb>", 40), (b"shen.<rrb>", 41),
                           (b"shen.<lsb>", 91), (b"shen.<rsb>", 93)):
            definition, = (line for line in source.splitlines()
                           if line.startswith(b"(defun " + name + b" "))
            self.assertRegex(definition, rb"\(shen\.hds=\? V\d+ " + str(byte).encode("ascii") + rb"\)")

    def test_exact_generated_wrapper_and_fixture_snapshot(self):
        request = transport.runner.read_json(FIXTURE.read_text())
        source = (ROOT / "Shen/shen/self_kill_single_generated.shen").read_text()
        prefix = (
            "\\\\ Generated by generate_self_kill_single.py; isolated probe, never verified.\n"
            "(define scx.single-snapshot\n  _ -> "
        )
        wrapper = (
            "(define scx.single-candidate\n"
            '  Input "ensures" ' + CERT + " ->\n"
            "    (scx.source-compare [(lj.decode-json Input) (lj.decode-json (scx.single-snapshot 0))])\n"
            "  _ _ _ -> [rejected])\n"
        )
        self.assertTrue(source.startswith(prefix))
        self.assertTrue(source.endswith(")\n"))
        self.assertEqual((ROOT / "Shen/shen/self_kill_single_wrapper.shen").read_text(), wrapper)
        embedded = source[len(prefix):-2]
        self.assertEqual(embedded, transport.wire(request))
        self.assertEqual(
            embedded.translate(str.maketrans("[]", "()")).encode("ascii"),
            transport.runner.json_data(transport.normalize(request)).encode("ascii"),
        )
        if transport.MODELED:
            # The Lean emitter is separately built from the reconstructed model.
            self.assertEqual(embedded, Path(transport.MODELED).read_text().strip())

    def test_json_reader_rejects_duplicate_keys_and_trailing_data(self):
        for raw in ('{"files":[],"files":[]}', '{"files":[]} true'):
            with self.subTest(raw=raw), self.assertRaises((transport.runner.BackendError, json.JSONDecodeError)):
                transport.runner.read_json(raw)


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to pinned Shen/JIT")
class SingleLawCandidateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.request = transport.runner.read_json(FIXTURE.read_text())

    def test_unprocessed_reader_lowers_brackets_without_evaluating(self):
        expression = (
            '(do (set *hush* false) '
            '(pr (and (= (sd.certificate "(jb (65))") [jb [65]]) '
            '(= (sd.certificate "[jb [65]]") [cons jb [cons [cons 65 []] []]]))))'
        )
        result = subprocess.run(
            [str(HOST), "eval", "-q", "-l", str(ROOT / "Shen/shen/driver.shen"), "-e", expression],
            cwd=ROOT, text=True, capture_output=True, check=True, timeout=60,
        )
        self.assertEqual(result.stdout.strip().splitlines()[-1], "true")

    def reader_probe(self, directory):
        normalized = transport.normalize(self.request)
        control = {**normalized, "version": "1.1"}

        def lower_lists(text):
            # Encode the expected unevaluated cons tree as parentheses,
            # so sd.read does not itself lower the expected side.
            stack = [[]]
            for token in text.replace("[", " [ ").replace("]", " ] ").split():
                if token == "[":
                    stack.append([])
                elif token == "]":
                    items = stack.pop()
                    stack[-1].append("".join(f"(cons {item} " for item in items)
                                     + "()" + ")" * len(items))
                else:
                    stack[-1].append(token)
            ((form,),) = stack
            return form

        source = (ROOT / "Shen/shen/self_kill_single_generated.shen").read_text()
        brackets = source.split("  _ -> ", 1)[1].removesuffix(")\n")
        request = directory / "request.sexp"
        changed = directory / "changed.sexp"
        literal = directory / "snapshot.sexp"
        lowered = directory / "cons-tree.sexp"
        request.write_text(transport.runner.json_data(normalized))
        changed.write_text(transport.runner.json_data(control))
        literal.write_text(brackets)
        lowered.write_text(lower_lists(transport.wire(self.request)))
        request_text = f"(read-file-as-string {json.dumps(str(request))})"
        raw_parse = f"(shen.<s-exprs> (shen.str->bytes {request_text}))"
        partial_parse = '(shen.<s-exprs> (shen.str->bytes " (jb (65))  ) jfalse 127"))'
        rejected_partial = (
            '(trap-error (do (read-from-string-unprocessed "(jb (65)) )") false) '
            '(lambda Error true))'
        )
        symbol_leaf = '(shen.<atom> (shen.str->bytes "jfalse 127"))'
        integer_leaf = '(shen.<atom> (shen.str->bytes "127) jb"))'
        expression = (
            "(let Snapshot (scx.single-snapshot 0) "
            f"(and (= (shen.str->bytes {request_text}) "
            f"(let Stream (open {json.dumps(str(request))} in) "
            "(let Bytes (sd.slurp Stream []) (do (close Stream) Bytes)))) "
            '(and (= (shen.str->bytes "") []) '
            '(and (= (shen.str->bytes "é") [195 169]) '
            f"(and (= (sd.read {json.dumps(str(literal))}) "
            f"(sd.read {json.dumps(str(lowered))})) "
            f"(and (= {raw_parse} [[] [Snapshot]]) "
            f"(and (= {partial_parse} [[41 32 106 102 97 108 115 101 32 49 50 55] [[jb [65]]]]) "
            f"(and {rejected_partial} "
            f"(and (= {symbol_leaf} [[32 49 50 55] jfalse]) "
            f"(and (= {integer_leaf} [[41 32 106 98] 127]) "
            f"(and (= (read-from-string-unprocessed {request_text}) [Snapshot]) "
            f"(and (= (sd.read {json.dumps(str(request))}) Snapshot) "
            f"(not (= (sd.read {json.dumps(str(changed))}) Snapshot))))))))))))))"
        )
        return expression, lowered.read_text()

    def test_inert_reader_matches_raw_embedded_snapshot(self):
        with tempfile.TemporaryDirectory() as directory:
            expression, _ = self.reader_probe(Path(directory))
            result = subprocess.run(
                [str(HOST), "eval", "-q",
                 "-l", str(ROOT / "Shen/shen/driver.shen"),
                 "-l", str(ROOT / "Shen/shen/self_kill_single_generated.shen"),
                 "-e", f"(do (set *hush* false) (pr {expression}))"],
                cwd=ROOT, text=True, capture_output=True, check=True, timeout=60,
            )
        self.assertEqual(result.stdout.strip().splitlines()[-1], "true")

    @unittest.skipUnless(YGGDRASIL.is_dir(), "set LYNX_SHEN_YGGDRASIL to pinned Yggdrasil")
    def test_native_reader_and_compiled_snapshot(self):
        runner = transport.runner
        self.assertEqual(runner.run(["git", "rev-parse", "HEAD"], cwd=YGGDRASIL).strip(),
                         runner.LOCK["yggdrasil"]["commit"])
        runner.run(["git", "diff", "--exit-code", "HEAD", "--",
                    "yggdrasil.shen", "builders", "KLambda", "Primitives"], cwd=YGGDRASIL)
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            expression, lowered = self.reader_probe(directory)
            wrapper = directory / "reader_probe.shen"
            wrapper.write_text(
                "".join(f"(load {runner.quoted(ROOT / 'Shen/shen' / module)})\n" for module in (
                    "driver.shen", "self_kill_single_generated.shen"))
                + f'(output "~A~%" {expression})\n')
            sliced = directory / "slice"
            sliced.mkdir()
            runner.run([runner.host(), "eval", "-q", "-l", "yggdrasil.shen", "-e",
                        f"(yggdrasil.shake [{runner.quoted(wrapper)}] {runner.quoted(sliced)})"],
                       cwd=YGGDRASIL, timeout=300)
            manifest = (sliced / "yggdrasil.manifest.txt").read_text().splitlines()
            self.assertIn("needs-eval=false", manifest)
            self.assertIn("cannot-reach=eval", manifest)
            compiled = (sliced / "self_kill_single_generated.kl").read_text().strip()
            header, body = compiled.split(") ", 1)
            self.assertRegex(header, r"^\(defun scx\.single-snapshot \(V\d+$")
            self.assertEqual(body.removesuffix(")"), lowered)
            binary = directory / "reader-probe"
            runner.run(["bash", YGGDRASIL / "builders/jit/build.sh", sliced, binary],
                       cwd=YGGDRASIL, env=dict(os.environ, SHEN_JIT=str(runner.host().parent.parent)),
                       timeout=300)
            self.assertEqual(runner.run([binary]).strip(), "true")

    def run_candidate(self, value, field='"ensures"', cert=CERT):
        expression = (
            "(do (set *hush* false) (pr (ca.json (scx.single-candidate "
            + transport.wire(value) + " " + field + " " + cert + "))))"
        )
        output = subprocess.run(
            [str(HOST), "eval", "-q",
             "-l", str(ROOT / "Shen/shen/codec.shen"),
             "-l", str(ROOT / "Shen/shen/self_kill_source_compare.shen"),
             "-l", str(ROOT / "Shen/shen/self_kill_single_generated.shen"),
             "-l", str(ROOT / "Shen/shen/self_kill_single_wrapper.shen"),
             "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"),
             "-e", expression],
            cwd=ROOT, text=True, capture_output=True, check=True, timeout=60,
        ).stdout.strip().splitlines()[-1]
        return json.JSONDecoder().raw_decode(output)[0]

    def test_only_original_single_law_with_explicit_payload(self):
        source, table, laws = self.request["files"]
        self.assertEqual([item["name"] for item in source["contents"]],
                         ["self_kill", "-self_kill/0-fun-0-", "self_kill_is_final:ensures"])
        self.assertEqual(len(table["contents"][0]["entries"]), 1)
        self.assertEqual([law["name"] for law in laws["contents"]], ["self_kill_is_final"])
        self.assertEqual(laws["contents"][0]["proof"]["source"], "(self-kill-all-runs 2 64)")
        self.assertEqual(self.run_candidate(self.request), ["candidate-only", "all-runs"])

    def test_changed_core_guard_table_expectation_and_payload_reject(self):
        mutations = []
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][1]["body"]["body"]["computation"]["name"] = "exit_signal"
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][0]["body"]["body"]["body"]["body"]["body"]["cases"][1]["guard"]["name"] = "=="
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][1]["contents"][0]["entries"][0]["captures"] = []
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][2]["body"]["body"]["args"][1]["value"] = "survived"
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][2]["contents"][0]["proof"]["source"] = "(self-kill-all-runs 2 63)"
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["unexpected"] = True
        mutations.append(item)
        for item in mutations:
            self.assertEqual(self.run_candidate(item), ["rejected"])

    def test_mode_and_proof_payload_are_exact(self):
        self.assertEqual(self.run_candidate(self.request, field='"reaches"'), ["rejected"])
        self.assertEqual(self.run_candidate(
            self.request,
            cert='[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs 2 63]]]'
        ), ["rejected"])
        self.assertEqual(self.run_candidate(
            self.request,
            cert='[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [witness]]]'
        ), ["rejected"])

    def test_only_span_changes_are_normalized_away(self):
        value = copy.deepcopy(self.request)
        value["files"][0]["contents"][0]["span"] = [123, 456]
        self.assertEqual(self.run_candidate(value), ["candidate-only", "all-runs"])


if __name__ == "__main__":
    unittest.main()
