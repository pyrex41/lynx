"""Runtime checks over original leanJ definitions and arbitrary dynamic Terms.

These regressions exercise trusted runtime code; they are not a proof of it.
Big Erlang integers and source variable IDs are transported as exact strings.
"""

from __future__ import annotations

import copy
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

from test_kernel import (HOST, ROOT, SHEN, MODULES, Symbol, atom, definition, fixture,
                         integer, json_data, local, node, remote, returned,
                         sexp, var)


def nil():
    return {"kind": "nil", "span": []}


def cons(head, tail):
    return {"kind": "cons", "head": head, "tail": tail, "span": []}


def bind(computation, name, body):
    return {"kind": "bind", "vars": [var(name)], "computation": computation,
            "body": body, "span": []}


def match(expression, cases):
    return {"kind": "match", "expressions": [expression], "span": [],
            "cases": [{"patterns": [pattern], "body": body, "span": []}
                      for pattern, body in cases]}


def value(tag, *args):
    return node("ev-" + tag, *args)


def float_term(negative, exponent, fraction):
    return value("float", Symbol("jtrue" if negative else "jfalse"), str(exponent), str(fraction))


def float_term_from_python(number):
    bits = int.from_bytes(struct.pack(">d", number), "big")
    return float_term_from_bits(bits)


def float_term_from_bits(bits):
    return float_term(bool(bits >> 63), (bits >> 52) & 0x7ff, bits & ((1 << 52) - 1))


def ok(result):
    return node("ok", result)


def trimmed_fixture(name, module, definitions, table_entries=None):
    program = json.loads((ROOT / f"test/fixtures/translations/{name}.json").read_text())
    files = []
    for file in program["files"]:
        if file["module"] == f"Erlang.{module}":
            file["contents"] = [item for item in file["contents"]
                                if item.get("kind") == "def" and item.get("name") in definitions]
            files.append(file)
        elif file["module"] == "Erlang.program":
            for item in file["contents"]:
                if item.get("kind") == "fun_table" and table_entries is not None:
                    item["entries"] = [entry for entry in item["entries"]
                                       if entry.get("name") in table_entries]
            files.append(file)
    program["files"] = files
    return program


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class RuntimeBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="lynx-shen-runtime-")
        self.directory = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def probe(self, program, args=(), refinements=(), expected=None, *,
              module="Erlang.subject", name="ensures", fuel=100, rejected=False):
        data_path = self.directory / "input.sexp"
        data_path.write_text(sexp([
            json_data(program), module, name, list(args), list(refinements),
            ok(value("atom", "true")) if expected is None else expected, fuel,
        ]) + "\n")
        probe_path = self.directory / "probe.shen"
        probe_path.write_text("""
(define rt.probe
  [Request Module Name Args Context Expected Fuel] ->
    (let Valid (sr.validate Request)
         Actual (sr.eval-call (sr.files Request) Module Name Args Context Fuel)
      (if (= Actual Expected) "PASS" (make-string "MISMATCH ~A" Actual))))
""")
        expression = (
            '(do (set *hush* false) '
            '(pr (trap-error (rt.probe (lj.decode-json '
            '(hd (read-from-string-unprocessed (read-file-as-string "'
            + str(data_path)
            + '"))))) (/. Error (cn "RAISED " (error-to-string Error))))))'
        )
        command = [str(HOST), "eval", "-q"]
        for source in MODULES:
            command += ["-l", str(SHEN / "shen" / source)]
        result = subprocess.run(
            command + ["-l", str(probe_path), "-e", expression], capture_output=True, text=True, cwd=ROOT,
            timeout=20,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("RAISED " if rejected else "PASS", result.stdout,
                      result.stdout + result.stderr)

    def test_scoped_return_lookup_stops_at_the_first_scope_even_on_miss(self):
        program = fixture(body=returned(atom("false")))
        matching_fact = node("returns", "Erlang.subject", "ensures", [], value("atom", "true"))
        matching_scope = node("scoped-return-facts", [matching_fact])
        empty_scope = node("scoped-return-facts", [])
        malformed_fact = node("returns", "Erlang.subject")
        scope_with_malformed_fact = node("scoped-return-facts", [malformed_fact, matching_fact])

        self.probe(program, refinements=[empty_scope, matching_scope],
                   expected=ok(value("atom", "false")))
        self.probe(program, refinements=[scope_with_malformed_fact, empty_scope])

    def test_frontend_integer_bitstring_segments_construct_exact_bytes(self):
        fixture_path = ROOT / "test/fixtures/translations/binary_construction.json"
        translated = json.loads(fixture_path.read_text())
        definitions = translated["files"][0]["contents"]
        mixed = next(definition for definition in definitions if definition["name"] == "integer_mixed")
        for segment_index, byte, last_bits in ((0, "32", "3"), (2, "248", "5")):
            with self.subTest(segment_index=segment_index):
                body = {"kind": "bitstring_constructor",
                        "segments": [mixed["body"]["segments"][segment_index]],
                        "span": mixed["body"]["span"]}
                self.probe(fixture(0, body), expected=ok(value("bitstring", [byte], last_bits)))

        default = next(definition for definition in definitions if definition["name"] == "integer_default")
        self.probe(fixture(1, default["body"]), [value("int", "42")],
                   expected=ok(value("bitstring", ["42"], "0")))

        # OTP: <<16#ABC:12/unsigned-little>> is bytes BC A0 with 12 bits;
        # Lean integerBits uses low bytes first and a high partial nibble last.
        little = copy.deepcopy(mixed["body"]["segments"][1])
        self.probe(fixture(1, {"kind": "bitstring_constructor", "segments": [little], "span": []}),
                   [value("int", "2748")], expected=ok(value("bitstring", ["188", "160"], "4")))

        # OTP: <<16#ABC:4/unit:3/unsigned-big>> has the ordinary big-endian 12-bit encoding.
        unit = next(definition for definition in definitions if definition["name"] == "integer_unit")
        unit_segment = copy.deepcopy(unit["body"]["segments"][0])
        unit_segment["size"] = integer(4)
        self.probe(fixture(1, {"kind": "bitstring_constructor", "segments": [unit_segment], "span": []}),
                   [value("int", "2748")], expected=ok(value("bitstring", ["171", "192"], "4")))

        little_unit = copy.deepcopy(little)
        little_unit["size"] = integer(4)
        little_unit["unit"] = 3
        self.probe(fixture(1, {"kind": "bitstring_constructor", "segments": [little_unit], "span": []}),
                   [value("int", "2748")], expected=ok(value("bitstring", ["188", "160"], "4")))

        truncated = dict(mixed["body"]["segments"][0])
        truncated["value"] = integer(9)
        body = {"kind": "bitstring_constructor", "segments": [truncated], "span": []}
        self.probe(fixture(0, body), expected=ok(value("bitstring", ["32"], "3")))

    def test_frontend_dynamic_integer_segment_widths_match_otp(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        examples = (
            ("integer_big", "2748", "8", value("bitstring", ["188"], "0")),
            ("integer_signed_big", "-128", "8", value("bitstring", ["128"], "0")),
            ("integer_little", "2748", "12", value("bitstring", ["188", "160"], "4")),
            ("integer_unit", "2748", "4", value("bitstring", ["171", "192"], "4")),
        )
        for name, number, size, expected in examples:
            with self.subTest(name=name):
                self.probe(fixture(2, definitions[name]["body"]),
                           [value("int", number), value("int", size)], expected=ok(expected))

        badarg = node("error", "error", value("atom", "badarg"))
        self.probe(fixture(2, definitions["integer_big"]["body"]),
                   [value("int", "1"), value("int", "-1")], expected=badarg)
        self.probe(fixture(2, definitions["integer_big"]["body"]),
                   [value("int", "1"), value("atom", "not_a_size")], expected=badarg)
        blocked = node("blocked", "bitstring construction exceeds the supported width")
        self.probe(fixture(2, definitions["integer_big"]["body"]),
                   [value("int", "1"), value("int", "5000")], expected=blocked)
        self.probe(fixture(2, definitions["integer_big"]["body"]),
                   [value("int", "1"), value("var", "symbolic_size")],
                   expected=node("blocked", "bitstring segment size is symbolic"))

    def test_float_to_binary_short_matches_otp_and_exact_lean_values(self):
        options = value("cons", value("atom", "short"), value("nil"))
        examples = (
            (1.5, "1.5"),
            (-0.0, "-0.0"),
            (0.1 + 0.2, "0.30000000000000004"),
            (1.0e20, "1.0e20"),
            (1.0e-9, "1.0e-9"),
            (5.0e-324, "5.0e-324"),
            (1.7976931348623157e308, "1.7976931348623157e308"),
        )
        for number, text in examples:
            with self.subTest(number=number):
                self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                           [float_term_from_python(number), options],
                           expected=ok(value("bitstring", [str(byte) for byte in text.encode("ascii")], "0")))

        short_text = value("bitstring", [str(byte) for byte in b"1.0"], "0")
        for option_list in (
            value("cons", value("atom", "short"), value("cons", value("atom", "compact"), value("nil"))),
            value("cons", value("atom", "compact"), value("cons", value("atom", "short"), value("nil"))),
            value("cons", value("atom", "short"), value("cons", value("atom", "short"), value("nil"))),
        ):
            self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                       [float_term_from_python(1.0), option_list], expected=ok(short_text))

        badarg = node("error", "error", value("atom", "badarg"))
        self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                   [float_term_from_python(1.0), value("cons",
                     value("tuple", [value("atom", "decimals"), value("int", "254")]),
                     value("nil"))],
                   expected=badarg)
        self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                   [float_term_from_python(1.0), value("cons",
                     value("tuple", [value("atom", "scientific"), value("int", "250")]),
                     value("nil"))],
                   expected=badarg)
        self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                   [float_term_from_python(1.0), value("cons", value("atom", "not_an_option"),
                                                       value("nil"))],
                   expected=badarg)
        fixed = value("tuple", [value("atom", "decimals"), value("int", "4")])
        self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                   [float_term_from_python(1.0), value("cons", fixed, value("nil"))],
                   expected=ok(value("bitstring", [str(byte) for byte in b"1.0000"], "0")))
        self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                   [float_term_from_python(1.0), value("var", "symbolic_options")],
                   expected=node("blocked", "float_to_binary options are symbolic"))
        self.probe(fixture(2, remote("float_to_binary", var(0), var(1))),
                   [value("int", "1"), options], expected=badarg)

    def test_float_to_binary_short_deterministic_otp27_raw_bit_samples(self):
        # Captured from Erlang/OTP 27.3.4.1 float_to_binary(F, [short]); the
        # fixed raw IEEE-754 encodings make this a reproducible differential set.
        examples = (
            (11253261400860483118, "-5.5827568689990926e-173"),
            (215949157385857699, "3.0537659474789933e-294"),
            (16171447351782428407, "-3.059362794757153e156"),
            (16651367480202511684, "-3.749069742891281e188"),
            (4365585768930793142, "7.520469405980396e-17"),
            (4358263859181091149, "2.3994372751296832e-17"),
            (5562363800934273421, "7.193307558112124e63"),
            (10289163178346922238, "-2.0310083164304059e-237"),
            (15759498863435527915, "-9.092269802474969e128"),
            (12041985802785446537, "-2.87807947340396e-120"),
            (2868113052781220305, "5.865912245417365e-117"),
            (10366818195388115407, "-3.05318587587329e-232"),
            (12655907134146453837, "-3.173520901718678e-79"),
            (5727266730904013450, "7.728572685314439e74"),
            (12431319714803885084, "-3.1340409430281516e-94"),
            (9191480922728706018, "2.6947843718784392e306"),
            (4140014713205697058, "6.25138433920356e-32"),
            (12472866105027784900, "-1.880951774433579e-91"),
            (5347425055366144220, "3.196324623684356e49"),
            (2088193838217598704, "4.4308226359474674e-169"),
            (10072944714571440716, "-7.171318354985517e-252"),
            (11849639404743642861, "-4.04513440947417e-133"),
            (15623320416437616062, "-6.933402154690111e119"),
            (6953460067490614383, "6.790292459457857e156"),
            (3210292042076816881, "4.381816981294992e-94"),
            (3696599845457632679, "1.407997851129436e-61"),
            (14499444610467492728, "-5.4358518274796335e44"),
            (8723213253187905733, "1.3450355449777058e275"),
            (3731589713921502875, "3.1450895584246406e-59"),
            (6077594444704752514, "2.046524884660357e98"),
            (17507750755005672302, "-6.561914735463231e245"),
            (1832504215866765208, "3.4891081251606945e-186"),
            (1, "5.0e-324"),
            (2, "1.0e-323"),
            (4503599627370495, "2.225073858507201e-308"),
            (4503599627370496, "2.2250738585072014e-308"),
            (4607182418800017407, "0.9999999999999999"),
            (4607182418800017408, "1.0"),
            (4845873199050653696, "9.007199254740992e15"),
            (4845873199050653697, "9.007199254740994e15"),
            (9218868437227405311, "1.7976931348623157e308"),
            (9223372036854775808, "-0.0"),
        )
        call = fixture(2, remote("float_to_binary", var(0), var(1)))
        options = value("cons", value("atom", "short"), value("nil"))
        for bits, text in examples:
            with self.subTest(bits=bits):
                expected = ok(value("bitstring", [str(byte) for byte in text.encode("ascii")], "0"))
                self.probe(call, [float_term_from_bits(bits), options], expected=expected)

    def test_float_to_binary_option_ranges_match_otp27(self):
        call = fixture(2, remote("float_to_binary", var(0), var(1)))
        number = float_term_from_python(1.0)
        badarg = node("error", "error", value("atom", "badarg"))
        for kind, valid_edge, invalid_edge in (("decimals", 253, 254),
                                                ("scientific", 249, 250)):
            valid = value("cons", value("tuple", [value("atom", kind), value("int", str(valid_edge))]),
                          value("nil"))
            invalid = value("cons", value("tuple", [value("atom", kind), value("int", str(invalid_edge))]),
                            value("nil"))
            text = "1." + "0" * valid_edge + ("e+00" if kind == "scientific" else "")
            expected = ok(value("bitstring", [str(ord(char)) for char in text], "0"))
            self.probe(call, [number, valid], expected=expected)
            self.probe(call, [number, invalid], expected=badarg)

    def test_float_to_binary_last_format_selector_matches_otp27(self):
        call = fixture(2, remote("float_to_binary", var(0), var(1)))
        number = float_term_from_python(1.25)
        short = value("atom", "short")
        def precision(kind, digits):
            return value("tuple", [value("atom", kind), value("int", str(digits))])

        short_text = ok(value("bitstring", ["49", "46", "50", "53"], "0"))
        invalid = node("error", "error", value("atom", "badarg"))
        for first, last, expected in (
            (precision("decimals", 254), short, short_text),
            (precision("scientific", -1), short, short_text),
            (precision("scientific", (1 << 59) - 1), short, short_text),
            (precision("scientific", 1 << 59), short, invalid),
            (short, precision("decimals", 254), invalid),
            (short, precision("scientific", -1),
             ok(value("bitstring", [str(byte) for byte in b"1.250000e+00"], "0"))),
            (short, precision("decimals", 1 << 32), ok(value("bitstring", ["49"], "0"))),
        ):
            options = value("cons", first, value("cons", last, value("nil")))
            self.probe(call, [number, options], expected=expected)

        symbolic = value("tuple", [value("atom", "decimals"), value("var", "precision")])
        options = value("cons", symbolic, value("cons", short, value("nil")))
        self.probe(call, [number, options], [["precision", Symbol("integer")]],
                   expected=node("blocked", "float_to_binary options are symbolic"))

    def test_float_to_binary_scientific_matches_otp27(self):
        call = fixture(2, remote("float_to_binary", var(0), var(1)))
        for number, digits, text in (
            (-0.0, 1, "-0.0e+00"),
            (1.25, 1, "1.2e+00"),
            (1.35, 1, "1.4e+00"),
            (9.99, 1, "1.0e+01"),
            (2.5, 0, "2e+00"),
            (5e-324, 6, "4.940656e-324"),
            (1.7976931348623157e308, 4, "1.7977e+308"),
            (1.25, None, "1.25000000000000000000e+00"),
        ):
            options = value("nil")
            if digits is not None:
                precision = value("tuple", [value("atom", "scientific"), value("int", str(digits))])
                options = value("cons", precision, options)
            with self.subTest(number=number, digits=digits):
                self.probe(call, [float_term_from_python(number), options],
                           expected=ok(value("bitstring", [str(ord(char)) for char in text], "0")))

    def test_float_to_binary_fixed_matches_otp27(self):
        call = fixture(2, remote("float_to_binary", var(0), var(1)))
        for number, digits, compact, text in (
            (1.25, 1, False, "1.3"),
            (2.675, 2, False, "2.67"),
            (9.99, 1, False, "10.0"),
            (-0.0, 3, True, "-0.0"),
            (1.25, 20, True, "1.25"),
            (1.0e16, 0, True, "1"),
            (1.0e16, 0, False, "10000000000000000"),
            (-1.0, 253, True, None),
        ):
            precision = value("tuple", [value("atom", "decimals"), value("int", str(digits))])
            options = value("cons", precision, value("nil"))
            if compact:
                options = value("cons", value("atom", "compact"), options)
            expected = (ok(value("bitstring", [str(ord(char)) for char in text], "0"))
                        if text is not None else node("error", "error", value("atom", "badarg")))
            with self.subTest(number=number, digits=digits, compact=compact):
                self.probe(call, [float_term_from_python(number), options], expected=expected)

    def test_frontend_binary64_float_segments_match_otp(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        one_half = float_term(False, 1023, 2251799813685248)
        negative_zero = float_term(True, 0, 0)
        smallest_subnormal = float_term(False, 0, 1)
        examples = (
            ("float_default", one_half,
             value("bitstring", ["63", "248", "0", "0", "0", "0", "0", "0"], "0")),
            ("float_little", one_half,
             value("bitstring", ["0", "0", "0", "0", "0", "0", "248", "63"], "0")),
            ("float_unit", negative_zero,
             value("bitstring", ["128", "0", "0", "0", "0", "0", "0", "0"], "0")),
            ("float_big", smallest_subnormal,
             value("bitstring", ["0", "0", "0", "0", "0", "0", "0", "1"], "0")),
        )
        for name, number, expected in examples:
            with self.subTest(name=name):
                self.probe(fixture(1, definitions[name]["body"]), [number], expected=ok(expected))

        # OTP converts integer operands to binary64 with ties-to-even.
        self.probe(fixture(1, definitions["float_default"]["body"]),
                   [value("int", "9007199254740993")],
                   expected=ok(value("bitstring", ["67", "64", "0", "0", "0", "0", "0", "0"], "0")))
        self.probe(fixture(1, definitions["float_default"]["body"]), [value("atom", "not_a_number")],
                   expected=node("error", "error", value("atom", "badarg")))
        self.probe(fixture(1, definitions["float_default"]["body"]),
                   [float_term(False, 2047, 0)],
                   expected=node("error", "error", value("atom", "badarg")))

    def test_frontend_binary16_and_binary32_float_segments_match_otp(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        one_and_a_half = float_term(False, 1023, 2251799813685248)
        cases = (
            ("float16", one_and_a_half, ["62", "0"]),
            ("float32", one_and_a_half, ["63", "192", "0", "0"]),
            # The least positive binary16 subnormal is 2^-24.
            ("float16", float_term(False, 999, 0), ["0", "1"]),
            # 2^-25 is exactly halfway and rounds to the even zero encoding.
            ("float16", float_term(False, 998, 0), ["0", "0"]),
            ("float16", float_term(True, 0, 0), ["128", "0"]),
            # Halfway between the largest subnormal and smallest normal rounds up.
            ("float16", float_term(False, 1008, 4499201580859392), ["4", "0"]),
            ("float32", float_term(False, 896, 4503599090499584), ["0", "128", "0", "0"]),
        )
        for name, number, expected_bytes in cases:
            with self.subTest(name=name, expected_bytes=expected_bytes):
                self.probe(fixture(1, definitions[name]["body"]), [number],
                           expected=ok(value("bitstring", expected_bytes, "0")))

        # Integer float segments are converted with OTP's exact float semantics.
        self.probe(fixture(1, definitions["float16"]["body"]), [value("int", "1536")],
                   expected=ok(value("bitstring", ["102", "0"], "0")))
        # OTP casts small integers straight to binary32; bignums go through binary64.
        for integer, expected in ((2**55 + 2**31 + 1, ["91", "0", "0", "1"]),
                                  (2**59 + 2**35 + 1, ["93", "0", "0", "0"])):
            self.probe(fixture(1, definitions["float32"]["body"]), [value("int", str(integer))],
                       expected=ok(value("bitstring", expected, "0")))

    def test_symbolic_binary64_segment_blocks_instead_of_raising_badarg(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definition = next(item for item in translated["files"][0]["contents"]
                          if item["name"] == "float_little")
        x = value("var", "x")
        for term in (x, value("float-neg", x)):
            self.probe(fixture(1, definition["body"]), [term],
                       expected=node("blocked", "float segment value is symbolic"))

    def test_frontend_binary16_and_binary32_float_patterns_decode_finite_values(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        one_and_a_half = float_term(False, 1023, 2251799813685248)
        half_one_and_a_half = float_term(False, 1023, 2251799813685248)
        single_one_and_a_half = float_term(False, 1023, 2251799813685248)
        self.probe(fixture(1, definitions["float16"]["body"]),
                   [value("bitstring", ["62", "0"], "0")],
                   expected=ok(value("tuple", [half_one_and_a_half,
                                                  value("bitstring", [], "0")])))
        self.probe(fixture(1, definitions["float32"]["body"]),
                   [value("bitstring", ["63", "192", "0", "0", "0", "0", "192", "63"], "0")],
                   expected=ok(value("tuple", [single_one_and_a_half, one_and_a_half])))
        self.probe(fixture(1, definitions["float16"]["body"]),
                   [value("bitstring", ["0", "1"], "0")],
                   expected=ok(value("tuple", [float_term(False, 999, 0),
                                                  value("bitstring", [], "0")])))
        # An all-ones exponent denotes infinity/NaN and cannot decode to an Erlang float term.
        self.probe(fixture(1, definitions["float16"]["body"]),
                   [value("bitstring", ["124", "0"], "0")],
                   expected=ok(value("atom", "other")))

    def test_frontend_binary64_float_patterns_reject_nonfinite_encodings(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        body = definitions["float64"]["body"]
        one_half_big = ["63", "248", "0", "0", "0", "0", "0", "0"]
        one_half_little = list(reversed(one_half_big))
        expected = ok(value("tuple", [float_term(False, 1023, 2251799813685248),
                                       float_term(False, 1023, 2251799813685248)]))
        self.probe(fixture(1, body), [value("bitstring", one_half_big + one_half_little, "0")],
                   expected=expected)
        infinity = ["127", "240", "0", "0", "0", "0", "0", "0"]
        self.probe(fixture(1, body), [value("bitstring", infinity + infinity, "0")],
                   expected=ok(value("atom", "other")))

    def test_frontend_dynamic_integer_pattern_widths_match_otp(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        external = definitions["integer_external_size"]["body"]
        self.probe(fixture(2, external), [value("int", "4"),
                   value("bitstring", ["171", "196", "16"], "4")],
                   expected=ok(value("tuple", [value("int", "2748"), value("bitstring", ["65"], "0")])) )
        self.probe(fixture(2, external), [value("int", "7"),
                   value("bitstring", ["171", "196", "16"], "4")],
                   expected=ok(value("atom", "other")))
        self.probe(fixture(2, external), [value("int", "-1"),
                   value("bitstring", ["171", "196", "16"], "4")],
                   expected=ok(value("atom", "other")))
        self.probe(fixture(2, external), [value("atom", "not_a_size"),
                   value("bitstring", ["171", "196", "16"], "4")],
                   expected=ok(value("atom", "other")))
        self.probe(fixture(2, external), [value("var", "symbolic_size"),
                   value("bitstring", ["171", "196", "16"], "4")],
                   expected=node("blocked", "earlier pattern is undecidable"))
        self.probe(fixture(2, external), [value("int", "1366"),
                   value("bitstring", ["0"] * 512, "0")],
                   expected=node("blocked", "earlier pattern is undecidable"))

        sized = definitions["integer_sized"]["body"]
        outer_cases = sized["body"]["cases"]
        outer_case = outer_cases[0]
        inner_match = outer_case["body"]
        inner_case = inner_match["cases"][0]
        combined_pattern = copy.deepcopy(outer_case["patterns"][0])
        combined_pattern["segments"] = ([outer_case["patterns"][0]["segments"][0]] +
                                         inner_case["patterns"][0]["segments"])
        body = match(var(0), [(combined_pattern, inner_case["body"])])
        self.probe(fixture(1, body), [value("bitstring", ["4", "224"], "4")],
                   expected=ok(value("tuple", [value("int", "4"), value("int", "-2"),
                                                value("bitstring", [], "0")])) )

    def test_iolist_to_binary_flattens_nested_lists_and_binary_tails(self):
        def cons(head, tail):
            return {"kind": "cons", "head": head, "tail": tail, "span": []}

        binary = {"kind": "bitstring", "bytes": [3, 4], "last_bits": 0, "span": []}
        iodata = cons(integer(1), cons(cons(integer(2), nil()), binary))
        self.probe(fixture(body=remote("iolist_to_binary", iodata)),
                   expected=ok(value("bitstring", ["1", "2", "3", "4"], "0")))
        self.probe(fixture(body=remote("iolist_to_binary", binary)),
                   expected=ok(value("bitstring", ["3", "4"], "0")))
        partial = {**binary, "bytes": [128], "last_bits": 1}
        for invalid in (integer(1), cons(integer(1), integer(2)), cons(integer(256), nil()), partial):
            self.probe(fixture(body=remote("iolist_to_binary", invalid)),
                       expected=node("error", "error", value("atom", "badarg")))
        self.probe(fixture(1, remote("iolist_to_binary", var())), [value("var", "x")],
                   expected=node("blocked", "symbolic iodata shape is undecided"))

    def test_atom_to_binary_uses_utf8_and_checks_latin1_range(self):
        for text, encoding in (("café", "utf8"), ("café", "latin1"),
                               ("🙂", "unicode"), ("", "latin1")):
            with self.subTest(text=text, encoding=encoding):
                data = text.encode("latin1" if encoding == "latin1" else "utf8")
                self.probe(fixture(body=remote("atom_to_binary", atom(text), atom(encoding))),
                           expected=ok(value("bitstring", [str(byte) for byte in data], "0")))
        self.probe(fixture(body=remote("atom_to_binary", atom("é"))),
                   expected=ok(value("bitstring", ["195", "169"], "0")))
        for source, encoding in (("🙂", "latin1"), ("ok", "unknown")):
            self.probe(fixture(body=remote("atom_to_binary", atom(source), atom(encoding))),
                       expected=node("error", "error", value("atom", "badarg")))
        self.probe(fixture(1, remote("atom_to_binary", var())), [value("var", "symbol")],
                   expected=node("blocked", "symbolic atom conversion is undecided"))

    def test_binary_to_atom_preserves_encodings_and_atom_limit_error_order(self):
        def binary(data):
            return {"kind": "bitstring", "bytes": list(data), "last_bits": 0, "span": []}

        for data, encoding, text in ((b"caf\xe9", "latin1", "café"),
                                     ("é🙂".encode(), "utf8", "é🙂"),
                                     (("é" * 255).encode(), "unicode", "é" * 255)):
            with self.subTest(encoding=encoding, bytes=len(data)):
                self.probe(fixture(body=remote("binary_to_atom", binary(data), atom(encoding))),
                           expected=ok(value("atom", text)))
        for data, error in ((b"\xc0\x80", "badarg"), (b"a" * 254 + b"\xff", "badarg"),
                            (b"a" * 255 + b"\xff", "system_limit"),
                            (b"\xff" * 1021, "system_limit")):
            with self.subTest(bytes=len(data), error=error):
                self.probe(fixture(body=remote("binary_to_atom", binary(data))),
                           expected=node("error", "error", value("atom", error)))

    def test_binary_to_integer_accepts_only_exact_signed_decimal(self):
        for digits, integer_value in (b"0", 0), (b"+007", 7), (b"-000", 0), (str(-(2**200)).encode(), -(2**200)):
            term = {"kind": "bitstring", "bytes": list(digits), "last_bits": 0, "span": []}
            self.probe(fixture(body=remote("binary_to_integer", term)),
                       expected=ok(value("int", str(integer_value))))
        for malformed in (b"", b"+", b"+-1", b" 1", b"1_2", b"1\x00"):
            term = {"kind": "bitstring", "bytes": list(malformed), "last_bits": 0, "span": []}
            self.probe(fixture(body=remote("binary_to_integer", term)),
                       expected=node("error", "error", value("atom", "badarg")))

    def test_integer_to_binary_preserves_exact_decimal_for_large_values(self):
        for number in (0, 10, -73, -(2**200 + 13)):
            with self.subTest(number=number):
                bytes_ = [str(code) for code in str(number).encode("ascii")]
                self.probe(fixture(body=remote("integer_to_binary", integer(number))),
                           expected=ok(value("bitstring", bytes_, "0")))
        program = fixture(1, remote("integer_to_binary", var()))
        self.probe(program, [value("var", "x")], [["x", Symbol("integer")]],
                   expected=node("blocked", "symbolic integer conversion is undecided"))
        self.probe(program, [value("atom", "x")],
                   expected=node("error", "error", value("atom", "badarg")))

    def test_binary_part_checks_exact_magnitude_and_signed_length(self):
        binary = {"kind": "bitstring", "bytes": [1, 2, 3], "last_bits": 0, "span": []}
        for start, length, expected in (
            (0, 2, ok(value("bitstring", ["1", "2"], "0"))),
            (2, -2, ok(value("bitstring", ["1", "2"], "0"))),
            (3, 0, ok(value("bitstring", [], "0"))),
            (2**200, 1, node("error", "error", value("atom", "badarg"))),
            (1, -(2**200), node("error", "error", value("atom", "badarg"))),
        ):
            with self.subTest(start=start, length=length):
                direct = remote("binary_part", binary, integer(start), integer(length))
                pair = {"kind": "tuple", "elements": [integer(start), integer(length)], "span": []}
                self.probe(fixture(body=direct), expected=expected)
                self.probe(fixture(body=remote("binary_part", binary, pair)), expected=expected)
        partial = {**binary, "last_bits": 1, "bytes": [128]}
        self.probe(fixture(body=remote("binary_part", partial, integer(0), integer(0))),
                   expected=node("error", "error", value("atom", "badarg")))

    def test_large_integer_segment_uses_exact_twos_complement(self):
        width = 129
        payload = -(2**130 + 1)
        segment = {"kind": "bitstring_constructor", "span": [], "segments": [
            {"type": "integer", "endian": "big", "signed": True, "unit": 1,
             "size": integer(width), "value": integer(payload), "span": []}
        ]}
        self.probe(fixture(body=segment),
                   expected=ok(value("bitstring", ["255"] * 16 + ["128"], "1")))

    def test_integer_segments_handle_full_width_and_discard_carry(self):
        for width, payload, byte in ((4096, -1, "255"), (128, -(2**128), "0"), (0, -1, "0")):
            segment = {"kind": "bitstring_constructor", "span": [], "segments": [
                {"type": "integer", "endian": "big", "signed": True, "unit": 1,
                 "size": integer(width), "value": integer(payload), "span": []}
            ]}
            with self.subTest(width=width, payload=payload):
                self.probe(fixture(body=segment), expected=ok(value("bitstring", [byte] * (width // 8), "0")))

    def test_bitstring_constructor_rejects_unsupported_endian_and_dynamic_width(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = translated["files"][0]["contents"]
        mixed = next(definition for definition in definitions if definition["name"] == "integer_mixed")
        dynamic = next(definition for definition in definitions if definition["name"] == "integer_big")
        invalid = next(definition for definition in definitions if definition["name"] == "integer_invalid_size")
        for segment, arity in ((mixed["body"]["segments"][1], 1),
                                (dynamic["body"]["segments"][0], 2),
                                (invalid["body"]["segments"][0], 1)):
            body = {"kind": "bitstring_constructor", "segments": [segment], "span": []}
            with self.subTest(segment=segment):
                self.probe(fixture(arity, body), rejected=True)
        oversized_unit = copy.deepcopy(dynamic["body"]["segments"][0])
        oversized_unit["size"] = integer(17)
        oversized_unit["unit"] = 256
        self.probe(fixture(1, {"kind": "bitstring_constructor", "segments": [oversized_unit], "span": []}),
                   rejected=True)

    def test_frontend_fixed_big_endian_integer_pattern_binds_signed_values(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = translated["files"][0]["contents"]
        integers = next(definition for definition in definitions if definition["name"] == "integers")
        first_case, fallback = integers["body"]["cases"]
        pattern = copy.deepcopy(first_case["patterns"][0])
        pattern["segments"] = pattern["segments"][:2]
        body = copy.deepcopy(first_case["body"])
        body["values"][0]["elements"] = body["values"][0]["elements"][:2]
        program_body = match(var(0), [
            (pattern, body),
            (copy.deepcopy(fallback["patterns"][0]), copy.deepcopy(fallback["body"])),
        ])
        bits = value("bitstring", ["165", "248", "0"], "4")
        self.probe(fixture(1, program_body), [bits],
                   expected=ok(value("tuple", [value("int", "165"), value("int", "-128")])))

    def test_wide_signed_pattern_decodes_without_native_word_overflow(self):
        pattern = {"kind": "bitstring_pattern", "span": [], "segments": [
            {"type": "integer", "endian": "big", "signed": True, "unit": 1,
             "size": integer(129), "value": var("number"), "span": []}
        ]}
        program = fixture(1, match(var(), [(pattern, returned(var("number")))]))
        bits = value("bitstring", ["128"] + ["0"] * 16, "1")
        self.probe(program, [bits], expected=ok(value("int", str(-(2**128)))))

    def test_frontend_integer_pattern_requires_exact_size_and_alignment(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        integers = next(definition for definition in translated["files"][0]["contents"]
                        if definition["name"] == "integers")
        first_case, fallback = integers["body"]["cases"]
        pattern = copy.deepcopy(first_case["patterns"][0])
        pattern["segments"] = pattern["segments"][:2]
        body = copy.deepcopy(first_case["body"])
        body["values"][0]["elements"] = body["values"][0]["elements"][:2]
        program_body = match(var(0), [
            (pattern, body),
            (copy.deepcopy(fallback["patterns"][0]), copy.deepcopy(fallback["body"])),
        ])
        for input_bits in (value("bitstring", ["165", "248", "0"], "0"),
                           value("bitstring", ["165", "248", "0"], "3")):
            with self.subTest(input_bits=input_bits):
                self.probe(fixture(1, program_body), [input_bits],
                           expected=ok(value("atom", "other")))

    def test_frontend_unaligned_literal_and_signed_integer_segments(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = translated["files"][0]["contents"]
        mixed = next(definition for definition in definitions if definition["name"] == "integer_mixed")
        pattern = {"kind": "bitstring_pattern",
                   "segments": [copy.deepcopy(mixed["body"]["segments"][0]),
                                copy.deepcopy(mixed["body"]["segments"][2])],
                   "span": []}
        matched_case = {"patterns": [pattern], "body": returned(atom("matched")), "span": []}
        catchall = {"patterns": [var(1)], "body": returned(atom("other")), "span": []}
        program_body = {"kind": "match", "expressions": [var(0)],
                        "cases": [matched_case, catchall], "span": []}
        self.probe(fixture(1, program_body), [value("bitstring", ["63"], "0")],
                   expected=ok(value("atom", "matched")))
        self.probe(fixture(1, program_body), [value("bitstring", ["31"], "0")],
                   expected=ok(value("atom", "other")))

    def test_frontend_little_endian_signed_and_unit_scaled_patterns(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        integers = next(definition for definition in translated["files"][0]["contents"]
                        if definition["name"] == "integers")
        little_segment = copy.deepcopy(integers["body"]["cases"][0]["patterns"][0]["segments"][2])
        little_pattern = {"kind": "bitstring_pattern", "segments": [little_segment], "span": []}
        little_body = match(var(0), [(little_pattern, returned(var("C"))),
                                     (var(1), returned(atom("other")))])
        # OTP <<-128:12/signed-little>> = <<128, 240:4>>; Lean integerBits agrees.
        self.probe(fixture(1, little_body), [value("bitstring", ["128", "240"], "4")],
                   expected=ok(value("int", "-128")))

        external = next(definition for definition in translated["files"][0]["contents"]
                        if definition["name"] == "integer_external_size")
        unit_segment = copy.deepcopy(external["body"]["cases"][0]["patterns"][0]["segments"][0])
        unit_segment["size"] = integer(4)
        unit_pattern = {"kind": "bitstring_pattern", "segments": [unit_segment], "span": []}
        unit_body = match(var(1), [(unit_pattern, returned(var("X"))),
                                   (var(2), returned(atom("other")))])
        self.probe(fixture(2, unit_body), [value("int", "4"), value("bitstring", ["171", "192"], "4")],
                   expected=ok(value("int", "2748")))

    def test_frontend_utf8_utf16_utf32_construction_matches_otp_and_lean(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        # OTP 28 and Lean utf*Segment agree on these boundary and supplementary scalars.
        examples = (
            ("utf8", "8364", ["226", "130", "172"]),
            ("utf8_little", "128512", ["240", "159", "152", "128"]),
            ("utf16", "128512", ["216", "61", "222", "0"]),
            ("utf16_little", "128512", ["61", "216", "0", "222"]),
            ("utf32", "1114111", ["0", "16", "255", "255"]),
            ("utf32_little", "1114111", ["255", "255", "16", "0"]),
        )
        for name, scalar, bytes_ in examples:
            with self.subTest(name=name):
                self.probe(fixture(1, definitions[name]["body"]), [value("int", scalar)],
                           expected=ok(value("bitstring", bytes_, "0")))

    def test_utf_construction_rejects_non_scalars_and_nonintegers(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        badarg = node("error", "error", value("atom", "badarg"))
        for name in ("utf8", "utf16", "utf32"):
            for input_value in (value("int", "-1"), value("int", "55296"),
                                value("int", "1114112"), value("atom", "not_an_integer")):
                with self.subTest(name=name, input_value=input_value):
                    self.probe(fixture(1, definitions[name]["body"]), [input_value], expected=badarg)

    def test_utf_construction_blocks_symbolic_integer_addition(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        utf8 = next(definition for definition in translated["files"][0]["contents"]
                    if definition["name"] == "utf8")
        symbolic = value("add", value("var", "x"), value("int", "1"))
        self.probe(fixture(1, utf8["body"]), [symbolic],
                   expected=node("blocked", "UTF segment value is symbolic"))

    def test_frontend_all_sized_binary_segments_preserve_bits_and_alignment(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        binary = value("bitstring", ["18", "52"], "0")
        bits = value("bitstring", ["171", "160"], "4")
        for name, input_value, expected in (
            ("binary_all", binary, ok(binary)),
            ("bitstring_all", bits, ok(bits)),
        ):
            with self.subTest(name=name):
                self.probe(fixture(1, definitions[name]["body"]), [input_value], expected=expected)

        symbolic = value("var", "tail")
        for name, refinement in (("binary_all", "binary"), ("bitstring_all", "unaligned-bitstring")):
            with self.subTest(name=name, refinement=refinement):
                self.probe(fixture(1, definitions[name]["body"]), [symbolic],
                           refinements=[["tail", Symbol(refinement)]], expected=ok(symbolic))
        self.probe(fixture(1, definitions["binary_all"]["body"]), [symbolic],
                   refinements=[["tail", Symbol("unaligned-bitstring")]],
                   expected=node("blocked", "binary segment value is symbolic"))

        mixed = definitions["binary_mixed"]["body"]
        self.probe(fixture(2, mixed), [bits, binary],
                   expected=ok(value("bitstring", ["53", "116", "36", "104"], "0")))
        # OTP: byte sized binary segments reject a partial trailing byte.
        self.probe(fixture(1, definitions["binary_all"]["body"]), [bits],
                   expected=node("error", "error", value("atom", "badarg")))

    def test_all_sized_binary_segments_require_divisibility_by_their_unit(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        constructor = next(item["body"] for item in translated["files"][0]["contents"]
                           if item["name"] == "binary_all")
        constructor["segments"][0]["unit"] = 3
        program = fixture(1, constructor)
        three_bits = value("bitstring", ["32"], "3")
        self.probe(program, [three_bits], expected=ok(three_bits))
        self.probe(program, [value("bitstring", ["1"], "0")],
                   expected=node("error", "error", value("atom", "badarg")))

    def test_sized_binary_resource_limits_block_instead_of_raising_badarg(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {item["name"]: item["body"] for item in translated["files"][0]["contents"]}
        data = value("bitstring", ["0"] * 513, "0")
        blocked = node("blocked", "bitstring construction exceeds the supported width")
        self.probe(fixture(1, definitions["binary_all"]), [data], expected=blocked)
        self.probe(fixture(2, definitions["binary_prefix"]), [data, value("int", "513")],
                   expected=blocked)
        self.probe(fixture(2, definitions["binary_prefix"]), [data, value("int", "1")],
                   expected=ok(value("bitstring", ["0"], "0")))

    def test_frontend_binary_and_bitstring_tail_units_match_otp(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        outputs = {"binary_tail": value("atom", "other"),
                   "bitstring_tail": value("tuple", [value("int", "5"), value("bitstring", ["140", "0"], "5")])}
        for name in ("binary_tail", "bitstring_tail"):
            body = definitions[name]["body"]
            case = body["cases"][0]
            program = match(var(0), [(case["patterns"][0], case["body"]),
                                     (body["cases"][1]["patterns"][0], body["cases"][1]["body"])])
            with self.subTest(name=name):
                self.probe(fixture(1, program), [value("bitstring", ["177", "128"], "0")],
                           expected=ok(outputs[name]))
        # A binary tail requires a byte-aligned remainder; a bitstring tail accepts 5 bits.
        binary_case = definitions["binary_tail"]["body"]["cases"]
        binary_program = match(var(0), [(binary_case[0]["patterns"][0], binary_case[0]["body"]),
                                        (binary_case[1]["patterns"][0], binary_case[1]["body"])])
        bits = value("bitstring", ["181"], "0")
        self.probe(fixture(1, binary_program), [bits], expected=ok(value("atom", "other")))

    def test_frontend_fixed_and_dynamic_binary_construction_sizes(self):
        translated = json.loads((ROOT / "test/fixtures/translations/binary_construction.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        source = value("bitstring", ["171", "205"], "0")
        body = definitions["binary_prefix"]["body"]
        # A fixed count of one consumes one byte; two consumes both bytes.
        for size, expected in ((1, value("bitstring", ["171"], "0")),
                               (2, source)):
            with self.subTest(kind="binary_prefix", size=size):
                self.probe(fixture(2, body), [source, value("int", str(size))],
                           expected=ok(expected))

        unit_body = definitions["bitstring_unit"]["body"]
        for size, expected in ((1, value("bitstring", ["160"], "3")),
                               (2, value("bitstring", ["168"], "6"))):
            with self.subTest(kind="bitstring_unit", size=size):
                self.probe(fixture(2, unit_body), [source, value("int", str(size))],
                           expected=ok(expected))
        badarg = node("error", "error", value("atom", "badarg"))
        self.probe(fixture(2, unit_body), [source, value("int", "6")], expected=badarg)
        for invalid_size in (value("int", "-1"), value("atom", "not_an_integer")):
            with self.subTest(invalid_size=invalid_size):
                self.probe(fixture(2, body), [source, invalid_size], expected=badarg)

    def test_frontend_sized_binary_patterns_use_scoped_values(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}

        binary_fixed = definitions["binary_fixed"]["body"]
        exact_11 = value("bitstring", ["176", "0"], "3")
        exact_19 = value("bitstring", ["181", "121", "160"], "3")
        self.probe(fixture(2, binary_fixed), [value("int", "1"), exact_11],
                   expected=ok(value("tuple", [value("int", "5"), value("bitstring", ["128"], "0")])) )
        self.probe(fixture(2, binary_fixed), [value("int", "2"), exact_19],
                   expected=ok(value("tuple", [value("int", "5"), value("bitstring", ["171", "205"], "0")])) )
        self.probe(fixture(2, binary_fixed), [value("int", "2"), exact_11],
                   expected=ok(value("atom", "other")))
        self.probe(fixture(2, binary_fixed), [value("int", "-1"), exact_11],
                   expected=ok(value("atom", "other")))
        self.probe(fixture(2, binary_fixed), [value("atom", "bad_size"), exact_11],
                   expected=ok(value("atom", "other")))
        self.probe(fixture(2, binary_fixed), [value("var", "symbolic_size"), exact_11],
                   expected=node("blocked", "earlier pattern is undecidable"))
        too_wide = value("bitstring", ["0"] * 512, "0")
        self.probe(fixture(2, binary_fixed), [value("int", "513"), too_wide],
                   expected=node("blocked", "earlier pattern is undecidable"))

        literal_pattern = copy.deepcopy(binary_fixed)
        literal_pattern["cases"][0]["patterns"][0]["segments"][1]["size"] = integer(1)
        self.probe(fixture(2, literal_pattern), [value("int", "0"), exact_11],
                   expected=ok(value("tuple", [value("int", "5"), value("bitstring", ["128"], "0")])) )

        unit_three = copy.deepcopy(binary_fixed)
        unit_three["cases"][0]["patterns"][0]["segments"][1]["unit"] = 3
        nine_bits = value("bitstring", ["176", "0"], "1")
        self.probe(fixture(2, unit_three), [value("int", "2"), nine_bits],
                   expected=ok(value("tuple", [value("int", "5"), value("bitstring", ["128"], "6")])) )

        binary_prefix = definitions["binary_prefix"]["body"]
        prefixed = value("bitstring", ["171", "205"], "0")
        self.probe(fixture(2, binary_prefix), [value("int", "1"), prefixed],
                   expected=ok(value("tuple", [value("bitstring", ["171"], "0"),
                                               value("int", "6"), value("bitstring", ["104"], "5")])))

    def test_frontend_utf_patterns_decode_scalars_and_preserve_bitstring_tails(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        cases = (
            ("utf8", ["226", "130", "172", "65"], "0", "8364", ["65"], "0"),
            ("utf16_little", ["61", "216", "0", "222", "65"], "0", "128512", ["65"], "0"),
            ("utf32", ["0", "16", "255", "255", "65"], "0", "1114111", ["65"], "0"),
        )
        for name, bytes_, last_bits, scalar, tail, tail_bits in cases:
            with self.subTest(name=name):
                self.probe(fixture(1, definitions[name]["body"]),
                           [value("bitstring", bytes_, last_bits)],
                           expected=ok(value("tuple", [value("int", scalar),
                                                       value("bitstring", tail, tail_bits)])))

    def test_utf_patterns_reject_malformed_scalar_encodings(self):
        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        definitions = {definition["name"]: definition for definition in translated["files"][0]["contents"]}
        malformed = (
            ("utf8", ["192", "175"], "0"),
            ("utf16", ["216", "0"], "0"),
            ("utf32", ["0", "0", "216", "0"], "0"),
        )
        for name, bytes_, last_bits in malformed:
            with self.subTest(name=name):
                self.probe(fixture(1, definitions[name]["body"]),
                           [value("bitstring", bytes_, last_bits)],
                           expected=ok(value("atom", "other")))

    def test_scoped_return_fact_unfolds_nested_helper(self):
        # A previously established helper(x) = x discharges a nested call.
        program = fixture(1, bind(local("helper", var(0)), "v",
                                  remote("=:=", var("v"), var(0))),
                          extra_definitions=[definition("helper", 1, match(var(0), [(nil(), returned(nil()))]))])
        x = value("var", "x")
        fact = node("returns", "Erlang.subject", "helper", [x], x)
        data_path = self.directory / "input.sexp"
        data_path.write_text(sexp([json_data(program), fact]) + "\n")
        probe_path = self.directory / "fact_probe.shen"
        probe_path.write_text("""
(define rt.fact-probe
  [Request Fact] ->
    (let Valid (sr.validate Request)
         Files (sr.files Request)
         Args [[ev-var "x"]]
         Context []
         Actual (sr.eval-call-with-facts Files "Erlang.subject" "ensures" Args Context 100 [Fact])
         Baseline (sr.eval-call Files "Erlang.subject" "ensures" Args Context 100)
         WrongModule (sr.eval-call-with-facts Files "Erlang.subject" "ensures" Args Context 100
           [[returns "Erlang.other" "helper" Args [ev-var "x"]]])
         WrongName (sr.eval-call-with-facts Files "Erlang.subject" "ensures" Args Context 100
           [[returns "Erlang.subject" "other" Args [ev-var "x"]]])
         WrongArgs (sr.eval-call-with-facts Files "Erlang.subject" "ensures" Args Context 100
           [[returns "Erlang.subject" "helper" [[ev-var "y"]] [ev-var "x"]]])
         WrongArity (sr.eval-call-with-facts Files "Erlang.subject" "ensures" Args Context 100
           [[returns "Erlang.subject" "helper" [] [ev-var "x"]]])
      (if (and (= Actual [ok [ev-atom "true"]])
               (and (= Baseline [blocked "earlier pattern is undecidable"])
                 (and (= Baseline WrongModule)
                   (and (= Baseline WrongName)
                     (and (= Baseline WrongArgs) (= Baseline WrongArity))))))
          "PASS" (make-string "MISMATCH ~A" Actual))))
""")
        expression = ('(do (set *hush* false) (pr (rt.fact-probe (lj.decode-json '
                      '(hd (read-from-string-unprocessed (read-file-as-string "'
                      + str(data_path) + '")))))))')
        command = [str(HOST), "eval", "-q"]
        for source in MODULES:
            command += ["-l", str(SHEN / "shen" / source)]
        result = subprocess.run(command + ["-l", str(probe_path), "-e", expression],
                                capture_output=True, text=True, cwd=ROOT, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("PASS", result.stdout, result.stdout + result.stderr)

    def test_eval_call_with_facts_bypasses_outer_call_but_reaches_inner_call(self):
        helper = definition("helper", 0, returned(atom("actual")))
        program = fixture(body=local("helper"), extra_definitions=[helper])
        data_path = self.directory / "injected_facts.sexp"
        data_path.write_text(sexp([json_data(program)]) + "\n")
        probe_path = self.directory / "injected_facts_probe.shen"
        probe_path.write_text("""
(define rt.injected-facts-probe
  [Request] ->
    (let Valid (sr.validate Request)
         Files (sr.files Request)
         Args []
         Context []
         Facts [[returns "Erlang.subject" "ensures" Args [ev-atom "outer-fact"]]
                [returns "Erlang.subject" "helper" Args [ev-atom "inner-fact"]]]
         Actual (sr.eval-call-with-facts Files "Erlang.subject" "ensures" Args Context 100 Facts)
         Baseline (sr.eval-call Files "Erlang.subject" "ensures" Args Context 100)
      (if (and (= Actual [ok [ev-atom "inner-fact"]])
               (= Baseline [ok [ev-atom "actual"]]))
          "PASS" (make-string "MISMATCH ~A / ~A" Actual Baseline))))
""")
        expression = (
            '(do (set *hush* false) (pr (trap-error (rt.injected-facts-probe '
            '(lj.decode-json (hd (read-from-string-unprocessed (read-file-as-string "'
            + str(data_path)
            + '"))))) (/. Error (cn "RAISED " (error-to-string Error))))))'
        )
        command = [str(HOST), "eval", "-q"]
        for source in MODULES:
            command += ["-l", str(SHEN / "shen" / source)]
        result = subprocess.run(
            command + ["-l", str(probe_path), "-e", expression],
            capture_output=True, text=True, cwd=ROOT, timeout=20,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("PASS", result.stdout, result.stdout + result.stderr)

    def test_original_fixture_executes_original_imported_definitions(self):
        program = json.loads((ROOT / "test/fixtures/translations/sum.json").read_text())
        self.probe(program, module="Erlang.sum", name="sum_empty_ensures")
        self.probe(program, [value("var", "x")], [["x", Symbol("integer")]],
                   module="Erlang.sum", name="sum_singleton_ensures")
        changed = copy.deepcopy(program)
        changed["files"][0]["contents"][1]["body"]["args"][1] = integer(1)
        self.probe(changed, expected=ok(value("atom", "false")),
                   module="Erlang.sum", name="sum_empty_ensures")

    def test_unrestricted_singleton_is_not_assumed_integer(self):
        program = json.loads((ROOT / "test/fixtures/translations/sum.json").read_text())
        self.probe(program, [value("var", "x")],
                   expected=node("blocked", "addition requires a known numeric case"),
                   module="Erlang.sum", name="sum_singleton_ensures")

    def test_noninteger_case_includes_float_and_other_term_constructors(self):
        program = fixture(1, remote("+", integer(0), var()))
        self.probe(program, [value("var", "x")], [["x", Symbol("noninteger")]],
                   node("blocked", "addition requires a known numeric case"))
        self.probe(program, [value("atom", "hello")],
                   expected=node("error", "error", value("atom", "badarith")))
        self.probe(program, [value("nil")],
                   expected=node("error", "error", value("atom", "badarith")))

    def test_integer_predicate_respects_only_proved_refinements(self):
        program = fixture(1, remote("is_integer", var()))
        self.probe(program, [value("var", "x")],
                   expected=node("blocked", "symbolic predicate is undecided"))
        self.probe(program, [value("var", "x")], [["x", Symbol("integer")]])
        self.probe(program, [value("var", "x")], [["x", Symbol("noninteger")]],
                   ok(value("atom", "false")))

    def test_addition_reassociates_only_established_integers(self):
        body = bind(remote("+", var(0), var(1)), 3,
                    remote("+", var(3), var(2)))
        program = fixture(3, body)
        args = [value("var", name) for name in ("x", "y", "z")]
        refinements = [[name, Symbol("integer")] for name in ("x", "y", "z")]
        self.probe(program, args, refinements,
                   ok(value("add", args[0], value("add", args[1], args[2]))))
        self.probe(program, args, refinements[:2],
                   node("blocked", "addition requires a known numeric case"))

    def test_unknown_earlier_pattern_blocks_catchall(self):
        body = match(var(), [(nil(), returned(atom("false"))),
                             (var("rest"), returned(atom("true")))])
        program = fixture(1, body)
        self.probe(program, [value("var", "x")],
                   expected=node("blocked", "earlier pattern is undecidable"))
        self.probe(program, [value("var", "x")], [["x", Symbol("noninteger")]],
                   node("blocked", "earlier pattern is undecidable"))
        self.probe(program, [value("var", "x")], [["x", Symbol("integer")]])

    def test_cons_is_not_restricted_to_proper_lists(self):
        body = match(var(), [(cons(var("head"), var("tail")), returned(var("tail"))),
                             (var("other"), returned(atom("false")))])
        self.probe(fixture(1, body), [value("cons", value("int", "1"), value("atom", "tail"))],
                   expected=ok(value("atom", "tail")))

    def test_exact_big_integer_literals_and_comparisons(self):
        a = 2**200 + 123
        b = a + 1
        self.probe(fixture(body=remote("==", integer(a), integer(b))),
                   expected=ok(value("atom", "false")))
        self.probe(fixture(body=returned(integer(-a))), expected=ok(value("int", str(-a))))
        self.probe(fixture(body=remote("+", integer(0), integer(a))),
                   expected=ok(value("int", str(a))))

    def test_source_identifier_precision_and_string_number_separation(self):
        a, b = 2**100, 2**100 + 1
        program = fixture(2, returned(var(b)))
        program["files"][0]["contents"][0]["params"] = [var(a), var(b)]
        self.probe(program, [value("int", "1"), value("int", "2")],
                   expected=ok(value("int", "2")))
        program["files"][0]["contents"][0]["params"] = [var(0), var("0")]
        program["files"][0]["contents"][0]["body"] = returned(var("0"))
        self.probe(program, [value("int", "1"), value("int", "2")],
                   expected=ok(value("int", "2")))

    def test_generated_source_identifiers_do_not_alias_numeric_or_textual_names(self):
        index = 2**100 + 1
        generated = {"generated": index}
        params = [var(index), var(str(index)), var(generated)]
        program = fixture(3, returned(var(generated)))
        program["files"][0]["contents"][0]["params"] = params
        self.probe(program, [value("int", "1"), value("int", "2"), value("int", "3")],
                   expected=ok(value("int", "3")))
        generated["extra"] = 0
        self.probe(program, rejected=True)

    def test_unicode_atom_names_cannot_collide_in_json_transport(self):
        # Shen/JIT's n->string emits a raw byte for codepoints below 256.
        # A decoder must encode UTF-8 explicitly: U+00C4 U+008D and U+010D
        # are different atom names, despite the former's raw-byte collision.
        for left, right in (("\u00c4\u008d", "\u010d"),
                            ("a\x00b", "a"), ("a\x00b", "a\x00c"), ("\x00", "")):
            with self.subTest(left=left, right=right):
                self.probe(fixture(body=remote("==", atom(left), atom(right))),
                           expected=ok(value("atom", "false")))

    def test_source_binder_does_not_capture_symbolic_parameter(self):
        body = bind(returned(integer(9)), "x", returned(var(0)))
        self.probe(fixture(1, body), [value("var", "x")],
                   expected=ok(value("var", "x")))
        echo = definition("echo", 1, returned(var(0)))
        body = bind(returned(integer(7)), "x", local("echo", var(0)))
        self.probe(fixture(1, body, extra_definitions=[echo]), [value("var", "x")],
                   expected=ok(value("var", "x")))

    def test_errors_propagate_through_original_bind(self):
        raised = {"kind": "raise", "class": "throw", "reason": atom("sentinel"), "span": []}
        self.probe(fixture(body=bind(raised, 0, returned(atom("true")))),
                   expected=node("error", "throw", value("atom", "sentinel")))

    def test_erlang_throw_and_exit_preserve_their_exception_classes(self):
        for bif, exception_class in (("throw", "throw"), ("exit", "exit")):
            with self.subTest(bif=bif):
                self.probe(fixture(body=remote(bif, atom("sentinel"))),
                           expected=node("error", exception_class, value("atom", "sentinel")))

    def test_recursion_exhausts_fuel_without_becoming_an_exception(self):
        loop = definition("loop", 0, local("loop"))
        self.probe(fixture(body=local("loop"), extra_definitions=[loop]),
                   expected=node("blocked", "fuel-exhausted"), fuel=30)

    def test_loose_equality_does_not_rule_out_an_equal_float(self):
        program = fixture(1, remote("==", integer(1), var()))
        self.probe(program, [value("var", "x")], [["x", Symbol("noninteger")]],
                   node("blocked", "symbolic predicate is undecided"))
        program["files"][0]["contents"][0]["body"]["name"] = "=:="
        self.probe(program, [value("var", "x")], [["x", Symbol("noninteger")]],
                   ok(value("atom", "false")))

    def test_unsupported_effect_and_purity_are_rejected(self):
        self.probe(fixture(body=remote("put", atom("key"), integer(1))), rejected=True)
        program = fixture()
        program["files"][0]["contents"][0]["purity"] = "concurrent"
        self.probe(program, rejected=True)
        program = fixture()
        program["files"][0]["contents"][0]["body"]["values"][0] = {"kind": "float", "value": 1}
        self.probe(program, rejected=True)

    def test_redefinitions_duplicate_binders_and_unbound_names_are_rejected(self):
        program = fixture()
        program["files"][0]["module"] = "Erlang.erlang"
        self.probe(program, rejected=True)
        program = fixture(1, match(var(), [(cons(var("x"), var("x")), returned(atom("true")))]))
        self.probe(program, [value("nil")], rejected=True)
        self.probe(fixture(body=returned(var("free"))), rejected=True)
        program = fixture()
        program["files"][0]["contents"].append(copy.deepcopy(program["files"][0]["contents"][0]))
        self.probe(program, rejected=True)

    def test_protocol_metadata_is_checked(self):
        program = fixture()
        program.update(command="verify", options={}, debug_dir="temporary/debug")
        self.probe(program)
        for change in ({"command": "run"}, {"options": {"trust": "native"}}, {"debug_dir": 1}):
            invalid = copy.deepcopy(program)
            invalid.update(change)
            self.probe(invalid, rejected=True)

    def test_tuple_construction_and_conversion(self):
        for arity in (0, 3):
            body = bind(remote("make_tuple", integer(arity), atom("item")), 0,
                        remote("tuple_to_list", var()))
            expected = value("nil")
            for _ in range(arity):
                expected = value("cons", value("atom", "item"), expected)
            self.probe(fixture(body=body), expected=ok(expected))
        for arity in (integer(-1), integer(16_777_216), atom("two")):
            self.probe(fixture(body=remote("make_tuple", arity, atom("item"))),
                       expected=node("error", "error", value("atom", "badarg")))
        self.probe(fixture(body=remote("make_tuple", integer(4097), atom("item"))),
                   expected=node("blocked", "tuple construction exceeds the Shen resource budget"))
        self.probe(fixture(1, remote("tuple_to_list", var())), [value("var", "x")],
                   expected=node("blocked", "symbolic tuple conversion is undecided"))

    def test_function_value_metadata_and_is_function_predicates(self):
        callback = {"kind": "function", "external": False, "module": "higher_order",
                    "name": "callback", "arity": 1, "captures": [], "span": []}
        function_value = bind(returned(callback), 0, remote("is_function", var(0)))
        self.probe(fixture(body=function_value))
        function_arity = bind(returned(callback), 0, remote("is_function", var(0), integer(1)))
        self.probe(fixture(body=function_arity))
        wrong_arity = bind(returned(callback), 0, remote("is_function", var(0), integer(2)))
        self.probe(fixture(body=wrong_arity),
                   expected=ok(value("atom", "false")))
        nonfunction = bind(returned(atom("hello")), 0, remote("is_function", var(0)))
        self.probe(fixture(body=nonfunction),
                   expected=ok(value("atom", "false")))

        symbolic = fixture(1, remote("is_function", var()))
        self.probe(symbolic, [value("var", "term")],
                   expected=node("blocked", "symbolic function predicate is undecided"))
        self.probe(symbolic, [value("var", "term")], [["term", Symbol("integer")]],
                   expected=ok(value("atom", "false")))
        symbolic_callback = fixture(1, remote("is_function", var(), integer(1)))
        self.probe(symbolic_callback, [value("var", "term")],
                   expected=node("blocked", "symbolic function predicate is undecided"))
        self.probe(fixture(body=remote("is_function", atom("hello"), atom("one"))),
                   expected=node("error", "error", value("atom", "badarg")))
        self.probe(fixture(body=remote("is_function", atom("hello"), integer(-1))),
                   expected=node("error", "error", value("atom", "badarg")))

        symbolic_arity = fixture(1, bind(remote("+", var(), integer(1)), 1,
                                         remote("is_function", atom("hello"), var(1))))
        self.probe(symbolic_arity, [value("var", "n")], [["n", Symbol("integer")]],
                   expected=node("blocked", "symbolic function arity is undecided"))

        huge_arity = 10**200 + 17
        huge_callback = copy.deepcopy(callback)
        huge_callback["arity"] = huge_arity
        exact_huge = bind(returned(huge_callback), 0,
                          remote("is_function", var(0), integer(huge_arity)))
        self.probe(fixture(body=exact_huge))
        off_by_one = bind(returned(huge_callback), 0,
                          remote("is_function", var(0), integer(huge_arity + 1)))
        self.probe(fixture(body=off_by_one), expected=ok(value("atom", "false")))

        for field, malformed in (("external", "false"), ("arity", -1),
                                 ("captures", {"kind": "nil", "span": []})):
            invalid = copy.deepcopy(callback)
            invalid[field] = malformed
            self.probe(fixture(body=bind(returned(invalid), 0,
                                         remote("is_function", var(0)))), rejected=True)

    def test_original_map_generator_fixture_preserves_empty_and_singleton_results(self):
        program = trimmed_fixture(
            "named_locals", "named_locals",
            {"map_generator", "-map_generator/1-lc$^0/1-"}, set(),
        )
        key, item = value("atom", "a"), value("int", "1")
        entry = [key, item]
        self.probe(program, [value("map", [])], expected=ok(value("nil")),
                   module="Erlang.named_locals", name="map_generator")
        self.probe(program, [value("map", [entry])],
                   expected=ok(value("cons", value("tuple", entry), value("nil"))),
                   module="Erlang.named_locals", name="map_generator")
        self.probe(program, [value("map", [entry, [value("atom", "b"), item]])],
                   expected=node("blocked", "map generator order or visible keys are undecided"),
                   module="Erlang.named_locals", name="map_generator")

    def test_original_higher_order_fixture_dispatches_known_pure_callbacks(self):
        callbacks = {"-map_returns_list_requires/2-fun-0-",
                     "-map_returns_list_requires/2-fun-1-"}
        program = trimmed_fixture("higher_order", "higher_order",
                                  callbacks | {"map"}, callbacks)
        for callback, expected_item in (
            ("-map_returns_list_requires/2-fun-0-", value("tuple", [value("int", "7")])),
            ("-map_returns_list_requires/2-fun-1-", value("int", "7")),
        ):
            function = value("function", Symbol("jfalse"), "higher_order", callback, "1", [])
            self.probe(program, [value("cons", value("int", "7"), value("nil")), function],
                       module="Erlang.higher_order", name="map",
                       expected=ok(value("cons", expected_item, value("nil"))))

        unknown = value("function", Symbol("jfalse"), "higher_order", "not_in_table", "1", [])
        self.probe(program, [value("cons", value("int", "7"), value("nil")), unknown],
                   module="Erlang.higher_order", name="map",
                   expected=node("error", "error", value("tuple", [value("atom", "badfun"), unknown])))

        wrong_arity = value("function", Symbol("jfalse"), "higher_order",
                            "-map_returns_list_requires/2-fun-0-", "2", [])
        arguments = value("cons", value("int", "7"), value("nil"))
        badarity = value("tuple", [value("atom", "badarity"),
                                    value("tuple", [wrong_arity, arguments])])
        self.probe(program, [arguments, wrong_arity], module="Erlang.higher_order", name="map",
                   expected=node("error", "error", badarity))

        self.probe(program, [arguments, value("var", "callback")],
                   module="Erlang.higher_order", name="map",
                   expected=node("blocked", "symbolic function application is undecided"))

    def test_full_higher_order_fixture_evaluates_its_premise_and_law(self):
        program = json.loads((ROOT / "test/fixtures/translations/higher_order.json").read_text())
        callback = value("function", Symbol("jfalse"), "higher_order",
                         "-map_returns_list_requires/2-fun-0-", "1", [])
        items = value("cons", value("int", "7"), value("nil"))
        self.probe(program, [items, callback], module="Erlang.higher_order",
                   name="map_returns_list_requires", expected=ok(value("atom", "true")))
        self.probe(program, [items, callback], module="Erlang.higher_order",
                   name="map_returns_list_ensures", expected=ok(value("atom", "true")))

    def test_function_identity_comparison_uses_identity_and_captures(self):
        first = {"kind": "function", "external": False, "module": "higher_order",
                 "name": "callback", "arity": 1, "captures": [], "span": []}
        same = copy.deepcopy(first)
        other_name = {**first, "name": "other_callback"}
        captured = {**first, "captures": [integer(4)]}
        other_capture = {**first, "captures": [integer(5)]}

        self.probe(fixture(body=remote("=:=", first, same)),
                   expected=ok(value("atom", "true")))
        self.probe(fixture(body=remote("=:=", first, other_name)),
                   expected=ok(value("atom", "false")))
        self.probe(fixture(body=remote("=:=", captured, other_capture)),
                   expected=ok(value("atom", "false")))

    def test_dispatch_rejects_tables_outside_the_immutable_program_table(self):
        callbacks = {"-map_returns_list_requires/2-fun-0-",
                     "-map_returns_list_requires/2-fun-1-"}
        program = trimmed_fixture("higher_order", "higher_order", callbacks | {"map"}, callbacks)
        program_file = next(file for file in program["files"] if file["module"] == "Erlang.program")
        table = next(item for item in program_file["contents"] if item["kind"] == "fun_table")

        with self.subTest("extra table"):
            extra = copy.deepcopy(program)
            extra_program = next(file for file in extra["files"] if file["module"] == "Erlang.program")
            extra_program["contents"].append(copy.deepcopy(table))
            self.probe(extra, rejected=True)

        with self.subTest("misplaced table"):
            misplaced = copy.deepcopy(program)
            source = next(file for file in misplaced["files"] if file["module"] == "Erlang.higher_order")
            source["contents"].append(copy.deepcopy(table))
            self.probe(misplaced, rejected=True)

    def test_dispatch_rejects_mislabeled_transitive_callback_dependencies(self):
        callbacks = {"-map_returns_list_requires/2-fun-0-",
                     "-map_returns_list_requires/2-fun-1-"}
        program = trimmed_fixture("higher_order", "higher_order", callbacks | {"map"}, callbacks)
        source = next(file for file in program["files"] if file["module"] == "Erlang.higher_order")
        callback = next(item for item in source["contents"]
                        if item.get("name") == "-map_returns_list_requires/2-fun-1-")

        callback["purity"] = "sequential"
        callback["body"] = remote("put", atom("key"), integer(1))
        self.probe(program, rejected=True)

    def test_dispatch_binds_real_leanj_function_captures(self):
        callback = "-make/1-fun-0-"
        program = trimmed_fixture("functions", "functions", {"make", callback}, {callback})
        program["files"][0]["dispatcher_purity"] = "apply"
        wrapper = definition("call_captured", 0,
                             bind(local("make", integer(10)), "callback",
                                  {"kind": "fun_call", "function": var("callback"),
                                   "args": [integer(3)], "span": []}))
        bad_callback = {"kind": "function", "external": False, "module": "functions",
                        "name": callback, "arity": 1, "captures": [], "span": []}
        bad_capture = definition("call_bad_capture", 0,
                                 bind(returned(bad_callback), "callback",
                                      {"kind": "fun_call", "function": var("callback"),
                                       "args": [integer(3)], "span": []}))
        program["files"][0]["contents"].extend([wrapper, bad_capture])
        self.probe(program, module="Erlang.functions", name="call_captured",
                   expected=ok(value("int", "13")))
        self.probe(program, module="Erlang.functions", name="call_bad_capture",
                   expected=node("blocked", "function capture count does not match table entry"))

    def test_maps_iterator_checks_shared_badmap_behavior(self):
        program = fixture(1, remote("iterator", var(), module="Erlang.maps"))
        wrong = value("int", "3")
        self.probe(program, [wrong], expected=node(
            "error", "error", value("tuple", [value("atom", "badmap"), wrong])))
        for concrete in (value("map", []), value("map", [[value("atom", "a"), wrong]])):
            self.probe(program, [concrete], expected=node(
                "blocked", "maps:iterator representation differs between Lean and OTP"))
        self.probe(program, [value("var", "input")],
                   expected=node("blocked", "symbolic map input is undecided"))

    def test_maps_to_list_blocks_iterator_inputs_outside_the_shared_model(self):
        program = fixture(1, remote("to_list", var(), module="Erlang.maps"))
        key, item = value("atom", "key"), value("int", "42")
        contents = value("map", [[key, item]])
        self.probe(program, [contents],
                   expected=ok(value("cons", value("tuple", [key, item]), value("nil"))))
        for iterator in (value("atom", "none"), value("cons", value("int", "0"), contents)):
            self.probe(program, [iterator],
                       expected=node("blocked", "maps:to_list iterator representation is unsupported"))
        self.probe(program, [item],
                   expected=node("error", "error", value("tuple", [value("atom", "badmap"), item])))

    def test_maps_next_preserves_shared_iterator_cases(self):
        program = fixture(1, remote("next", var(0), module="Erlang.maps"))
        none = value("atom", "none")
        key = value("atom", "key")
        tuple_iterator = value("tuple", [key, value("int", "42"), value("atom", "arbitrary_tail")])
        self.probe(program, [none], expected=ok(none))
        self.probe(program, [tuple_iterator], expected=ok(tuple_iterator))
        self.probe(program, [value("tuple", [key, none])],
                   expected=node("error", "error", value("atom", "badarg")))

        nil = value("nil")
        pair_list = value("cons", value("tuple", [key, none]), nil)
        otp_iterator = value("cons", value("int", "0"), value("map", [[key, none]]))
        for iterator in (nil, pair_list, otp_iterator):
            self.probe(program, [iterator],
                       expected=node("blocked", "maps:next list iterator differs between Lean and OTP"))
        self.probe(program, [value("var", "iterator")],
                   expected=node("blocked", "symbolic maps:next iterator is undecided"))

    def test_maps_fold_uses_checked_function_table_and_blocks_model_mismatches(self):
        program = fixture()
        source = program["files"][0]
        source["imports"].append("Erlang.maps")
        source["contents"].append(definition("fold_sum", 3,
            remote("+", var(1), var(2))))
        source["contents"].append(definition("fold_raises", 3,
            {"kind": "raise", "class": "error", "reason": atom("fold_failure"), "span": []}))
        callback = {"kind": "function", "external": False, "module": "subject",
                    "name": "fold_callback", "arity": 3, "captures": [], "span": []}
        table_entry = {
            "module": "subject", "name": "fold_callback", "captures": [],
            "args": [var("key"), var("value"), var("acc")],
            "body": remote("fold_sum", var("key"), var("value"), var("acc"),
                            module="Erlang.subject"),
            "purity": "pure", "span": [],
        }
        raising_entry = {**table_entry, "name": "fold_raising_callback",
                         "body": remote("fold_raises", var("key"), var("value"),
                                         var("acc"), module="Erlang.subject")}
        program["files"].append({
            "module": "Erlang.program", "file": "program.erl",
            "imports": ["Erlang.subject"],
            "contents": [{"kind": "fun_table", "name": "fun_table",
                          "entries": [table_entry, raising_entry], "span": []}],
        })
        entries = [(atom("a"), integer(7)), (atom("b"), integer(4))]
        call = remote("fold", callback, integer(10),
                      {"kind": "map", "entries": [], "span": []}, module="Erlang.maps")
        program["files"][0]["contents"][0]["body"] = call
        self.probe(program, expected=ok(value("int", "10")))
        call["args"][2] = atom("none")
        self.probe(program, expected=ok(value("int", "10")))

        call["args"][2] = {"kind": "map", "entries": [
            {"key": key, "value": item} for key, item in entries], "span": []}
        # The leanJ map decoder stores source entries in reverse order.
        pairs = [[value("atom", "b"), value("int", "4")],
                 [value("atom", "a"), value("int", "7")]]
        order_key = node("map-fold-order", pairs)
        assignment = node("map-order-assignment", order_key, pairs)
        self.probe(program, refinements=[assignment], expected=ok(value("int", "21")))
        self.probe(program, refinements=[node("map-order-search")],
                   expected=node("need-map-order", order_key, pairs))
        self.probe(program, expected=node("blocked", "map fold order is unspecified"))

        pair_list = cons({"kind": "tuple", "elements": [atom("a"), integer(7)], "span": []}, nil())
        call["args"][2] = pair_list
        self.probe(program, expected=node(
            "blocked", "maps:fold pair-list input differs between Lean and OTP"))
        call["args"][2] = {"kind": "tuple", "elements": [atom("a"), integer(7), nil()], "span": []}
        self.probe(program, expected=node(
            "blocked", "maps:fold tuple iterator differs between Lean and OTP"))

        call["args"][0] = {**callback, "name": "fold_raising_callback"}
        call["args"][2] = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(7)}], "span": []}
        self.probe(program, expected=node("error", "error", value("atom", "fold_failure")))
        # An empty map never invokes the callback, so even the same throwing
        # callback returns the accumulator normally. This distinguishes the
        # helper's iteration/return order from eager callback validation.
        call["args"][2] = {"kind": "map", "entries": [], "span": []}
        call["args"][1] = atom("false")
        self.probe(program, expected=ok(value("atom", "false")))

        call["args"][0] = {**callback, "arity": 2}
        call["args"][2] = atom("not_a_map")
        self.probe(program, expected=node("error", "error", value("atom", "badarg")))
        call["args"][0] = callback
        self.probe(program, expected=node("error", "error",
            value("tuple", [value("atom", "badmap"), value("atom", "not_a_map")])))

        symbolic_callback = fixture(1, remote("fold", var(0), integer(0), nil(),
                                                module="Erlang.maps"))
        symbolic_callback["files"][0]["imports"].append("Erlang.maps")
        self.probe(symbolic_callback, [value("var", "callback")],
                   expected=node("blocked", "symbolic maps:fold function is undecided"))

        symbolic_input = fixture(1, remote("fold", callback, integer(0), var(0),
                                           module="Erlang.maps"))
        symbolic_input["files"][0]["imports"].append("Erlang.maps")
        symbolic_input["files"][0]["contents"].append(definition(
            "fold_sum", 3, remote("+", var(1), var(2))))
        symbolic_input["files"].append({
            "module": "Erlang.program", "file": "program.erl",
            "imports": ["Erlang.subject"],
            "contents": [{"kind": "fun_table", "name": "fun_table",
                          "entries": [table_entry], "span": []}],
        })
        self.probe(symbolic_input, [value("var", "input")],
                   expected=node("blocked", "symbolic maps:fold input is undecided"))

    def test_maps_filter_uses_checked_function_table_and_preserves_iterator_parity(self):
        program = fixture()
        source = program["files"][0]
        source["imports"].append("Erlang.maps")
        source["contents"].extend([
            definition("filter_two", 2, remote("=:=" , var(1), integer(2))),
            definition("filter_nonboolean", 2, returned(integer(1))),
            definition("filter_raises", 2,
                       {"kind": "raise", "class": "error", "reason": atom("filter_failure"),
                        "span": []}),
        ])
        predicate = {"kind": "function", "external": False, "module": "subject",
                     "name": "filter_callback", "arity": 2, "captures": [], "span": []}

        def table_entry(name, target):
            return {
                "module": "subject", "name": name, "captures": [],
                "args": [var("key"), var("value")],
                "body": remote(target, var("key"), var("value"), module="Erlang.subject"),
                "purity": "pure", "span": [],
            }

        entries = [table_entry("filter_callback", "filter_two"),
                   table_entry("filter_nonboolean_callback", "filter_nonboolean"),
                   table_entry("filter_raising_callback", "filter_raises")]
        program["files"].append({
            "module": "Erlang.program", "file": "program.erl",
            "imports": ["Erlang.subject"],
            "contents": [{"kind": "fun_table", "name": "fun_table",
                          "entries": entries, "span": []}],
        })
        map_input = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(2)},
            {"key": atom("b"), "value": integer(3)}], "span": []}
        singleton = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(2)}], "span": []}
        call = remote("filter", predicate, singleton, module="Erlang.maps")
        program["files"][0]["contents"][0]["body"] = call

        expected_map = value("map", [[value("atom", "a"), value("int", "2")]])
        self.probe(program, expected=ok(expected_map))
        call["args"][1] = {"kind": "map", "entries": [], "span": []}
        self.probe(program, expected=ok(value("map", [])))
        call["args"][1] = atom("none")
        self.probe(program, expected=ok(value("map", [])))

        call["args"][1] = map_input
        pairs = [[value("atom", "b"), value("int", "3")],
                 [value("atom", "a"), value("int", "2")]]
        order_key = node("map-filter-order", pairs)
        assignment = node("map-order-assignment", order_key, pairs)
        self.probe(program, refinements=[assignment], expected=ok(expected_map))
        self.probe(program, refinements=[node("map-order-search")],
                   expected=node("need-map-order", order_key, pairs))
        self.probe(program, expected=node("blocked", "map filter order is unspecified"))

        pair_list = cons({"kind": "tuple", "elements": [atom("a"), integer(2)], "span": []}, nil())
        call["args"][1] = pair_list
        self.probe(program, expected=node(
            "blocked", "maps:filter pair-list input differs between Lean and OTP"))
        call["args"][1] = {"kind": "tuple", "elements": [atom("a"), integer(2), nil()], "span": []}
        self.probe(program, expected=node(
            "blocked", "maps:filter tuple iterator differs between Lean and OTP"))
        call["args"][1] = atom("not_a_map")
        self.probe(program, expected=node("error", "error",
            value("tuple", [value("atom", "badmap"), value("atom", "not_a_map")])))

        call["args"][0] = {**predicate, "name": "filter_nonboolean_callback"}
        call["args"][1] = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(2)}], "span": []}
        self.probe(program, expected=node("error", "error",
            value("tuple", [value("atom", "case_clause"), value("int", "1")])))
        call["args"][0] = {**predicate, "name": "filter_raising_callback"}
        self.probe(program, expected=node("error", "error", value("atom", "filter_failure")))
        call["args"][0] = {**predicate, "arity": 3}
        self.probe(program, expected=node("error", "error", value("atom", "badarg")))

        symbolic_predicate = fixture(1, remote("filter", var(0), nil(), module="Erlang.maps"))
        symbolic_predicate["files"][0]["imports"].append("Erlang.maps")
        self.probe(symbolic_predicate, [value("var", "predicate")], expected=node(
            "blocked", "symbolic maps:filter predicate is undecided"))
        symbolic_input = fixture(1, remote("filter", predicate, var(0), module="Erlang.maps"))
        symbolic_input["files"][0]["imports"].append("Erlang.maps")
        self.probe(symbolic_input, [value("var", "input")], expected=node(
            "blocked", "symbolic maps:filter input is undecided"))

    def test_maps_intersect_with_uses_checked_callbacks_in_each_shared_key_order(self):
        program = fixture()
        source = program["files"][0]
        source["imports"].append("Erlang.maps")
        source["contents"].extend([
            definition("intersect_subtract", 3, remote("-", var(1), var(2))),
            definition("intersect_order_error", 3, match(var(0), [
                (atom("a"), {"kind": "raise", "class": "error", "reason": atom("first_a"), "span": []}),
                (atom("b"), {"kind": "raise", "class": "error", "reason": atom("first_b"), "span": []}),
                (var("other"), returned(integer(0))),
            ])),
        ])
        combiner = {"kind": "function", "external": False, "module": "subject",
                    "name": "intersect_callback", "arity": 3, "captures": [], "span": []}

        def table_entry(name, target):
            return {
                "module": "subject", "name": name, "captures": [],
                "args": [var("key"), var("left_value"), var("right_value")],
                "body": remote(target, var("key"), var("left_value"), var("right_value"),
                                module="Erlang.subject"),
                "purity": "pure", "span": [],
            }

        entries = [table_entry("intersect_callback", "intersect_subtract"),
                   table_entry("intersect_order_callback", "intersect_order_error")]
        program["files"].append({
            "module": "Erlang.program", "file": "program.erl",
            "imports": ["Erlang.subject"],
            "contents": [{"kind": "fun_table", "name": "fun_table",
                          "entries": entries, "span": []}],
        })
        left_map = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(3)},
            {"key": atom("b"), "value": integer(8)}], "span": []}
        right_map = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(1)},
            {"key": atom("b"), "value": integer(10)}], "span": []}
        source["contents"].extend([
            definition("intersect_symbolic_left", 1,
                       remote("intersect_with", combiner, var(0), right_map,
                              module="Erlang.maps")),
            definition("intersect_symbolic_right", 1,
                       remote("intersect_with", combiner, left_map, var(0),
                              module="Erlang.maps")),
        ])
        call = remote("intersect_with", combiner, left_map, right_map,
                      module="Erlang.maps")
        program["files"][0]["contents"][0]["body"] = call
        left_pairs = [[value("atom", "b"), value("int", "8")],
                      [value("atom", "a"), value("int", "3")]]
        right_pairs = [[value("atom", "b"), value("int", "10")],
                       [value("atom", "a"), value("int", "1")]]
        order_key = node("map-combine-order", "intersect_with", left_pairs, right_pairs)
        calls = [[key, left, right] for (key, left), (_, right) in zip(left_pairs, right_pairs)]
        selected_left = node("map-order-assignment", order_key, calls)
        result = value("map", [[value("atom", "b"), value("int", "-2")],
                                [value("atom", "a"), value("int", "2")]])
        self.probe(program, refinements=[selected_left], expected=ok(result))
        self.probe(program, refinements=[node("map-order-search")],
                   expected=node("need-map-order", order_key, calls))
        self.probe(program, expected=node("blocked", "map callback order is unspecified"))

        call["args"][0] = {**combiner, "name": "intersect_order_callback"}
        self.probe(program, refinements=[selected_left],
                   expected=node("error", "error", value("atom", "first_b")))
        reverse_assignment = node("map-order-assignment", order_key, list(reversed(calls)))
        self.probe(program, refinements=[reverse_assignment],
                   expected=node("error", "error", value("atom", "first_a")))

        call["args"][0] = combiner
        call["args"][1] = {"kind": "map", "entries": [], "span": []}
        call["args"][2] = {"kind": "map", "entries": [], "span": []}
        self.probe(program, expected=ok(value("map", [])))
        call["args"][0] = {**combiner, "name": "unlisted_intersect_callback"}
        call["args"][1] = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(1)}], "span": []}
        call["args"][2] = {"kind": "map", "entries": [
            {"key": atom("b"), "value": integer(2)}], "span": []}
        self.probe(program, expected=ok(value("map", [])))
        call["args"][0] = combiner
        call["args"][1] = atom("bad_left")
        self.probe(program, expected=node("error", "error",
            value("tuple", [value("atom", "badmap"), value("atom", "bad_left")])))
        call["args"][1] = {"kind": "map", "entries": [], "span": []}
        call["args"][2] = atom("bad_right")
        self.probe(program, expected=node("error", "error",
            value("tuple", [value("atom", "badmap"), value("atom", "bad_right")])))

        call["args"][0] = {**combiner, "arity": 2}
        self.probe(program, expected=node("error", "error", value("atom", "badarg")))
        symbolic_combiner = fixture(1, remote("intersect_with", var(0), left_map, right_map,
                                               module="Erlang.maps"))
        symbolic_combiner["files"][0]["imports"].append("Erlang.maps")
        self.probe(symbolic_combiner, [value("var", "combiner")], expected=node(
            "blocked", "symbolic maps:intersect_with combiner is undecided"))
        self.probe(program, [value("var", "left")], module="Erlang.subject",
                   name="intersect_symbolic_left", expected=node(
                       "blocked", "symbolic left map input is undecided"))
        self.probe(program, [value("var", "right")], module="Erlang.subject",
                   name="intersect_symbolic_right", expected=node(
                       "blocked", "symbolic right map input is undecided"))

    def test_maps_merge_with_uses_checked_callbacks_in_each_shared_key_order(self):
        program = fixture()
        source = program["files"][0]
        source["imports"].append("Erlang.maps")
        source["contents"].extend([
            definition("merge_subtract", 3, remote("-", var(1), var(2))),
            definition("merge_order_error", 3, match(var(0), [
                (atom("a"), {"kind": "raise", "class": "error", "reason": atom("first_a"), "span": []}),
                (atom("b"), {"kind": "raise", "class": "error", "reason": atom("first_b"), "span": []}),
                (var("other"), returned(integer(0))),
            ])),
        ])
        combiner = {"kind": "function", "external": False, "module": "subject",
                    "name": "merge_callback", "arity": 3, "captures": [], "span": []}

        def table_entry(name, target):
            return {
                "module": "subject", "name": name, "captures": [],
                "args": [var("key"), var("left_value"), var("right_value")],
                "body": remote(target, var("key"), var("left_value"), var("right_value"),
                                module="Erlang.subject"),
                "purity": "pure", "span": [],
            }

        entries = [table_entry("merge_callback", "merge_subtract"),
                   table_entry("merge_order_callback", "merge_order_error")]
        program["files"].append({
            "module": "Erlang.program", "file": "program.erl",
            "imports": ["Erlang.subject"],
            "contents": [{"kind": "fun_table", "name": "fun_table",
                          "entries": entries, "span": []}],
        })
        left_map = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(3)},
            {"key": atom("b"), "value": integer(8)},
            {"key": atom("left_only"), "value": integer(4)}], "span": []}
        right_map = {"kind": "map", "entries": [
            {"key": atom("a"), "value": integer(1)},
            {"key": atom("b"), "value": integer(10)},
            {"key": atom("right_only"), "value": integer(5)}], "span": []}
        call = remote("merge_with", combiner, left_map, right_map,
                      module="Erlang.maps")
        program["files"][0]["contents"][0]["body"] = call
        left_pairs = [[value("atom", "left_only"), value("int", "4")],
                      [value("atom", "b"), value("int", "8")],
                      [value("atom", "a"), value("int", "3")]]
        right_pairs = [[value("atom", "right_only"), value("int", "5")],
                       [value("atom", "b"), value("int", "10")],
                       [value("atom", "a"), value("int", "1")]]
        order_key = node("map-combine-order", "merge_with", left_pairs, right_pairs)
        calls = [[key, left, right]
                 for (key, left), (_, right) in zip(left_pairs[1:], right_pairs[1:])]
        selected_right = node("map-order-assignment", order_key, calls)
        expected = value("map", [
            [value("atom", "b"), value("int", "-2")],
            [value("atom", "a"), value("int", "2")],
            [value("atom", "right_only"), value("int", "5")],
            *left_pairs,
        ])
        self.probe(program, refinements=[selected_right], expected=ok(expected))
        self.probe(program, refinements=[node("map-order-search")],
                   expected=node("need-map-order", order_key, calls))
        self.probe(program, expected=node("blocked", "map callback order is unspecified"))

        call["args"][0] = {**combiner, "name": "merge_order_callback"}
        self.probe(program, refinements=[selected_right],
                   expected=node("error", "error", value("atom", "first_b")))
        reverse_assignment = node("map-order-assignment", order_key, list(reversed(calls)))
        self.probe(program, refinements=[reverse_assignment],
                   expected=node("error", "error", value("atom", "first_a")))

        call["args"][0] = {**combiner, "name": "unlisted_merge_callback"}
        call["args"][2] = {"kind": "map", "entries": [], "span": []}
        self.probe(program, expected=ok(value("map", left_pairs)))
        call["args"][2] = {"kind": "map", "entries": [
            {"key": atom("new"), "value": integer(9)}], "span": []}
        self.probe(program, refinements=[node("map-order-assignment",
            [[value("atom", "new"), value("int", "9")]],
            [[value("atom", "new"), value("int", "9")]])],
            expected=ok(value("map", [[value("atom", "new"), value("int", "9")],
                                        *left_pairs])))

        call["args"][0] = {**combiner, "arity": 2}
        self.probe(program, expected=node("error", "error", value("atom", "badarg")))
        call["args"][0] = combiner
        call["args"][1] = atom("bad_left")
        self.probe(program, expected=node("error", "error",
            value("tuple", [value("atom", "badmap"), value("atom", "bad_left")])) )
        call["args"][1] = left_map
        call["args"][2] = atom("bad_right")
        self.probe(program, expected=node("error", "error",
            value("tuple", [value("atom", "badmap"), value("atom", "bad_right")])) )

        symbolic = fixture(1, remote("merge_with", combiner, left_map, var(0),
                                     module="Erlang.maps"))
        symbolic["files"][0]["imports"].append("Erlang.maps")
        self.probe(symbolic, [value("var", "right")], expected=node(
            "blocked", "symbolic right map input is undecided"))


    def test_integer_witness_refines_a_nested_return_fact(self):
        program = fixture(1, bind(local("helper", var(0)), "v",
                                  bind(remote("+", var("v"), integer(1)), "sum",
                                       remote("is_integer", var("sum")))),
                          extra_definitions=[definition("helper", 1, returned(var(0)))])
        data_path = self.directory / "integer_witness.sexp"
        data_path.write_text(sexp(json_data(program)) + "\n")
        probe_path = self.directory / "integer_witness.shen"
        probe_path.write_text("""
(define rt.witness-probe
  Request ->
    (let Valid (sr.validate Request)
         Files (sr.files Request)
         Args [[ev-var "x"]]
         Goal [returns "Erlang.subject" "ensures" Args [ev-atom "true"]]
         Allowed [Goal [returns "Erlang.subject" "helper" Args [ev-atom "true"]]]
         Exist [exists-integer "v" [returns "Erlang.subject" "helper" Args [ev-var "v"]]]
         Fact [returns "Erlang.subject" "helper" Args [ev-var "fresh"]]
         Proof [exists-integer-elim Exist "fresh" [exists-integer-evaluate]
                  [with-fact Fact [hypothesis] [evaluate]]]
      (sj.check-context Files Allowed [["x" integer]] [] Goal Proof)))
""")
        expression = ('(do (set *hush* false) (pr (rt.witness-probe (lj.decode-json '
                      '(hd (read-from-string-unprocessed (read-file-as-string "'
                      + str(data_path) + '")))))))')
        command = [str(HOST), "eval", "-q"]
        for source in MODULES:
            command += ["-l", str(SHEN / "shen" / source)]
        result = subprocess.run(command + ["-l", str(probe_path), "-e", expression],
                                capture_output=True, text=True, cwd=ROOT, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip().splitlines()[-1], "true", result.stderr)


if __name__ == "__main__":
    unittest.main()
