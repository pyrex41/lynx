"""Shared first-order operations must match their committed generated files."""
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]


class ReplayGenerationTests(unittest.TestCase):
    def test_shen_operations_are_fresh(self):
        subprocess.run(["python3", str(ROOT / "Shen/scripts/generate_single_root_replay_ops.py"), "--check-shen"],
                       cwd=ROOT, check=True, timeout=20)

    def test_both_outputs_are_fresh_when_lean_is_present(self):
        if not (ROOT / "Lean/Lynx/Shen/SingleRootReplayGenerated.lean").exists():
            self.skipTest("Lean source is absent in the Shen-only export")
        subprocess.run(["python3", str(ROOT / "Shen/scripts/generate_single_root_replay_ops.py"), "--check"],
                       cwd=ROOT, check=True, timeout=20)

    def test_spec_mutation_changes_both_targets_and_duplicate_cases_fail(self):
        import copy
        import importlib.util
        import json

        path = ROOT / "Shen/scripts/generate_single_root_replay_ops.py"
        spec = importlib.util.spec_from_file_location("replay_ops_generator", path)
        generator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        changed = copy.deepcopy(original)
        changed["pick"]["cases"][0]["position"] = 1
        old_shen, old_lean = generator.render(original)
        new_shen, new_lean = generator.render(changed)
        self.assertNotEqual(old_shen, new_shen)
        self.assertNotEqual(old_lean, new_lean)
        duplicate = copy.deepcopy(original)
        duplicate["pick"]["cases"][1]["index"] = 0
        with self.assertRaises(ValueError):
            generator.render(duplicate)

    def test_check_rejects_stale_outputs_after_spec_mutation(self):
        if not (ROOT / "Lean/Lynx/Shen/SingleRootReplayGenerated.lean").exists():
            self.skipTest("Lean source is absent in the Shen-only export")
        import json
        import shutil
        import tempfile

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for relative in ("Shen/scripts", "Shen/spec", "Shen/shen", "Lean/Lynx/Shen"):
                (root / relative).mkdir(parents=True, exist_ok=True)
            for relative in ("Shen/scripts/generate_single_root_replay_ops.py",
                             "Shen/spec/single_root_replay_ops.json",
                             "Shen/shen/single_root_replay_generated.shen",
                             "Shen/shen/single_root_replay_pick.shen",
                             "Shen/shen/single_root_replay_decision.shen",
                             "Shen/shen/single_root_replay_decrement.shen",
                             "Shen/shen/single_root_replay_atom_goal.shen",
                             "Shen/shen/single_root_replay_self.shen",
                             "Shen/shen/single_root_replay_send.shen",
                             "Shen/shen/single_root_replay_handle.shen",
                             "Shen/shen/single_root_replay_select.shen",
                             "Shen/shen/single_root_replay_keep.shen",
                             "Shen/shen/single_root_replay_received.shen",
                             "Shen/shen/single_root_replay_receive.shen",
                             "Shen/shen/single_root_replay_steps.shen",
                             "Shen/shen/single_root_replay_return.shen",
                             "Lean/Lynx/Shen/SingleRootReplayGenerated.lean"):
                shutil.copyfile(ROOT / relative, root / relative)
            script = root / "Shen/scripts/generate_single_root_replay_ops.py"
            subprocess.run(["python3", str(script), "--check"], cwd=root, check=True, timeout=20)
            spec_path = root / "Shen/spec/single_root_replay_ops.json"
            spec = json.loads(spec_path.read_text())
            spec["pick"]["cases"][0]["position"] = 1
            spec_path.write_text(json.dumps(spec))
            stale = subprocess.run(["python3", str(script), "--check"], cwd=root,
                                   text=True, capture_output=True, timeout=20)
            self.assertNotEqual(stale.returncode, 0)
            self.assertIn("single_root_replay_pick.shen", stale.stderr)
            self.assertIn("SingleRootReplayGenerated.lean", stale.stderr)

    def test_decision_tree_mutation_changes_both_targets(self):
        import copy
        import importlib.util
        import json

        spec_path = ROOT / "Shen/scripts/generate_single_root_replay_ops.py"
        loader = importlib.util.spec_from_file_location("replay_ops_generator", spec_path)
        generator = importlib.util.module_from_spec(loader)
        loader.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        changed = copy.deepcopy(original)
        changed["decision"]["else"]["then"]["else"] = "continue"
        old_shen, old_lean = generator.render(original)
        new_shen, new_lean = generator.render(changed)
        self.assertNotEqual(old_shen, new_shen)
        self.assertNotEqual(old_lean, new_lean)
        broken = copy.deepcopy(original)
        broken["decision"]["if"] = "unknown_condition"
        with self.assertRaises(ValueError):
            generator.render(broken)

    def test_root_rule_order_mutation_changes_both_targets(self):
        import copy
        import importlib.util
        import json

        path = ROOT / "Shen/scripts/generate_single_root_replay_ops.py"
        spec = importlib.util.spec_from_file_location("replay_ops_generator", path)
        generator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        changed = copy.deepcopy(original)
        changed["root_rules"][2], changed["root_rules"][4] = changed["root_rules"][4], changed["root_rules"][2]
        old_shen, old_lean = generator.render(original)
        new_shen, new_lean = generator.render(changed)
        self.assertNotEqual(old_shen, new_shen)
        self.assertNotEqual(old_lean, new_lean)
        duplicate = copy.deepcopy(original)
        duplicate["root_rules"][0] = duplicate["root_rules"][1]
        with self.assertRaises(ValueError):
            generator.render(duplicate)

    def test_send_ast_mutations_change_both_targets_and_wrong_type_fails(self):
        import copy
        import importlib.util
        import json

        path = ROOT / "Shen/scripts/generate_single_root_replay_ops.py"
        spec = importlib.util.spec_from_file_location("replay_ops_generator", path)
        generator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        old_shen, old_lean = generator.render(original)
        for key, replacement in (("queue", {"op": "queue"}),
                                 ("environment", {"op": "environment"}), ("target", 1)):
            changed = copy.deepcopy(original)
            changed["send_transform"][key] = replacement
            new_shen, new_lean = generator.render(changed)
            self.assertNotEqual(old_shen, new_shen)
            self.assertNotEqual(old_lean, new_lean)
        broken = copy.deepcopy(original)
        broken["send_transform"]["queue"] = {"op": "environment"}
        with self.assertRaises(ValueError):
            generator.render(broken)

    def test_receive_ast_mutations_change_both_targets_and_invalid_cases_fail(self):
        import copy
        import importlib.util
        import json

        path = ROOT / "Shen/scripts/generate_single_root_replay_ops.py"
        spec = importlib.util.spec_from_file_location("replay_ops_generator", path)
        generator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        old_shen, old_lean = generator.render(original)
        mutations = (("scan", {"op": "first_equal", "on_skip": "drop"}),
                     ("environment", {"op": "environment"}),
                     ("mailbox", {"op": "original"}), ("receiver", 1))
        for key, replacement in mutations:
            changed = copy.deepcopy(original)
            changed["receive_transform"][key] = replacement
            new_shen, new_lean = generator.render(changed)
            self.assertNotEqual(old_shen, new_shen)
            self.assertNotEqual(old_lean, new_lean)
        for key, replacement in (("on_absent", "succeed"), ("mailbox", {"op": "queue"})):
            broken = copy.deepcopy(original)
            broken["receive_transform"][key] = replacement
            with self.assertRaises(ValueError):
                generator.render(broken)

    def test_handle_ast_mutations_change_both_targets_and_invalid_cases_fail(self):
        import copy
        import importlib.util
        import json

        path = ROOT / "Shen/scripts/generate_single_root_replay_ops.py"
        spec = importlib.util.spec_from_file_location("replay_ops_generator", path)
        generator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        old_shen, old_lean = generator.render(original)
        mutations = (("queue", {"op": "original"}), ("mailbox", {"op": "mailbox"}),
                     ("receiver", 1), ("source", 1))
        for key, replacement in mutations:
            changed = copy.deepcopy(original)
            changed["handle_transform"][key] = replacement
            new_shen, new_lean = generator.render(changed)
            self.assertNotEqual(old_shen, new_shen)
            self.assertNotEqual(old_lean, new_lean)
        for key, replacement in (("on_empty", "succeed"), ("queue", {"op": "mailbox"})):
            broken = copy.deepcopy(original)
            broken["handle_transform"][key] = replacement
            with self.assertRaises(ValueError):
                generator.render(broken)

    def test_self_and_return_ast_mutations_change_both_targets(self):
        import copy
        import importlib.util
        import json

        path = ROOT / "Shen/scripts/generate_single_root_replay_ops.py"
        spec = importlib.util.spec_from_file_location("replay_ops_generator", path)
        generator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        old_shen, old_lean = generator.render(original)
        mutations = (("self_transform", "environment", {"op": "environment"}),
                     ("self_transform", "process", 1), ("self_transform", "pid", 1),
                     ("return_transform", "queue", {"op": "empty"}),
                     ("return_transform", "mailbox", {"op": "empty"}),
                     ("return_transform", "value", {"op": "atom", "value": "other"}),
                     ("return_transform", "environment", {"op": "bind_result", "name": "$bad", "tail": {"op": "environment"}}),
                     ("return_transform", "process", 1))
        for group, key, replacement in mutations:
            changed = copy.deepcopy(original)
            changed[group][key] = replacement
            new_shen, new_lean = generator.render(changed)
            self.assertNotEqual(old_shen, new_shen, (group, key))
            self.assertNotEqual(old_lean, new_lean, (group, key))
        broken = copy.deepcopy(original)
        broken["return_transform"]["queue"] = {"op": "mailbox"}
        with self.assertRaises(ValueError):
            generator.render(broken)
