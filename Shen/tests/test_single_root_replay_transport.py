"""Finite audit of the diagnostic replay's Python-to-Shen JSON transport."""
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Shen/scripts"))
import runner
import single_root_replay as replay

HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


def expected_string(value):
    # Construct the expected Shen string independently of lj.decode-json.
    result = '""'
    for byte in reversed(value.encode("utf-8")):
        result = f'(cn (n->string {byte}) {result})'
    return result


def expected(value):
    if value is None:
        return "jnull"
    if value is True:
        return "jtrue"
    if value is False:
        return "jfalse"
    if isinstance(value, runner.FloatLexeme):
        return f'[jf {expected_string(value)}]'
    if isinstance(value, int):
        return f'[ji {expected_string(str(value))}]'
    if isinstance(value, str):
        return expected_string(value)
    if isinstance(value, list):
        return '[ja [' + ' '.join(map(expected, value)) + ']]'
    return '[jo [' + ' '.join(f'[{expected_string(k)} {expected(v)}]' for k, v in value.items()) + ']]'


class JsonInputTests(unittest.TestCase):
    def test_rejects_ambiguous_or_non_json_inputs(self):
        for raw in ('{"x":1,"x":2}', '{"x":{"y":1,"y":2}}', 'NaN', 'Infinity', '-Infinity'):
            with self.subTest(raw=raw), self.assertRaises(runner.BackendError):
                runner.read_json(raw)
        for raw in ('"\\ud800"', '"\\udfff"'):
            with self.subTest(raw=raw), self.assertRaises(runner.BackendError):
                replay.transport_data(runner.read_json(raw))


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class ReplayTransportTests(unittest.TestCase):
    def test_literal_transport_decodes_to_independently_constructed_values(self):
        raw_values = [
            'null', 'true', 'false', '[]', '{}',
            '0', '-1', '123456789012345678901234567890', '-0',
            '0.0', '-0.0', '0e0', '1E+20', '1.234567890123456789e-99',
            '""', '"\\u0000\\n\\t\\r\\\\\\\""',
            '"\\u007f\\u0080\\u07ff\\u0800\\ud7ff\\ue000\\uffff\\ud83d\\ude00"',
            '"[jb [65]] ) (simple-error \\"injected\\") \\u03bb"',
            '{"[jo]": ["jnull", null, true, false, 0, 0.0, {"\\u03bb": "\\ud83d\\ude00"}]}',
        ]
        values = [runner.read_json(raw) for raw in raw_values]
        checks = [f'(= (lj.decode-json {replay.transport_data(v)}) {expected(v)})' for v in values]
        expression = '(do (set *hush* false) (pr [' + ' '.join(checks) + ']))'
        result = subprocess.run([str(HOST), 'eval', '-q', '-l', str(ROOT / 'Shen/shen/codec.shen'),
                                 '-e', expression], cwd=ROOT, text=True, capture_output=True,
                                timeout=30, check=True)
        self.assertEqual(result.stdout.strip().splitlines()[-1].strip(),
                         '[' + ' '.join(['true'] * len(values)) + ']')


if __name__ == '__main__':
    unittest.main()
