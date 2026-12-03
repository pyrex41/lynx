import copy
import importlib.util
from pathlib import Path
import unittest


spec = importlib.util.spec_from_file_location("compile_rules", Path(__file__).with_name("compile_rules.py"))
compiler = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compiler)


class RuleCompilerTest(unittest.TestCase):
    def test_generated_source_is_static(self):
        code = compiler.compile_rules(compiler.RULES)
        self.assertNotIn("(eval", code)
        self.assertIn("(seqgen.derives [A | Context] B P)", code)

    def test_host_and_ordinary_are_both_driven_by_the_table(self):
        rules = copy.deepcopy(compiler.RULES)
        rules[0]["tag"] = "given"
        ordinary = compiler.compile_rules(rules)
        host = compiler.compile_datatype(rules)
        self.assertIn("Context G given", ordinary)
        self.assertIn("given : (seqgenhost.proves [G | Context] G)", host)
        self.assertIn("P : (seqgenhost.proves [A | Context] B)", host)
        self.assertNotIn("(eval", host)

    def test_bad_tables_rejected(self):
        variants = []
        rules = copy.deepcopy(compiler.RULES)
        rules[2]["premises"][0][1] = "$Missing"
        variants.append(rules)
        rules = copy.deepcopy(compiler.RULES)
        rules[2]["premises"][0][0] = ["extend", "$Missing"]
        variants.append(rules)
        rules = copy.deepcopy(compiler.RULES)
        rules[3]["premises"].pop()
        variants.append(rules)
        rules = copy.deepcopy(compiler.RULES)
        rules[2]["goal"] = ["implies", "$A", "$A"]
        variants.append(rules)
        rules = copy.deepcopy(compiler.RULES)
        rules[0]["tag"] = "assume) (eval"
        variants.append(rules)
        rules = copy.deepcopy(compiler.RULES)
        rules[0]["goal"] = "$Context"
        variants.append(rules)
        rules = copy.deepcopy(compiler.RULES)
        rules[1]["guard"] = None
        variants.append(rules)
        for rules in variants:
            with self.subTest(rules=rules), self.assertRaises(ValueError):
                compiler.compile_rules(rules)
            with self.subTest(host_rules=rules), self.assertRaises(ValueError):
                compiler.compile_datatype(rules)


if __name__ == "__main__":
    unittest.main()
