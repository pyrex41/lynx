#!/usr/bin/env python3
"""Generate restricted first-order replay operations for Lean and Shen."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / "Shen/spec/single_root_replay_ops.json"
SHEN = ROOT / "Shen/shen/single_root_replay_generated.shen"
LEAN = ROOT / "Lean/Lynx/Shen/SingleRootReplayGenerated.lean"
SHEN_RECEIVE = {name: ROOT / f"Shen/shen/single_root_replay_{name}.shen"
                for name in ("select", "keep", "received", "receive")}
SHEN_DECREMENT = ROOT / "Shen/shen/single_root_replay_decrement.shen"
SHEN_ATOM_GOAL = ROOT / "Shen/shen/single_root_replay_atom_goal.shen"
SHEN_DECISION = ROOT / "Shen/shen/single_root_replay_decision.shen"
SHEN_PICK = ROOT / "Shen/shen/single_root_replay_pick.shen"
SHEN_STEPS = ROOT / "Shen/shen/single_root_replay_steps.shen"
SHEN_HANDLE = ROOT / "Shen/shen/single_root_replay_handle.shen"
SHEN_SEND = ROOT / "Shen/shen/single_root_replay_send.shen"
SHEN_SELF = ROOT / "Shen/shen/single_root_replay_self.shen"
SHEN_RETURN = ROOT / "Shen/shen/single_root_replay_return.shen"


TESTS = {"empty": ("empty", "Empty"), "fuel_positive": ("fuelPositive", "FuelPositive"),
         "step_valid": ("stepValid", "StepValid"), "branch_found": ("branchFound", "BranchFound"),
         "event_matches": ("eventMatches", "EventMatches")}
DECISIONS = {"terminal": ("terminal", "terminal"), "fuel": ("fuel", "fuel"),
             "invalid_step": ("invalidStep", "invalid-step"), "mismatch": ("mismatch", "mismatch"),
             "continue": ("continueStep", "continue-step")}


def decision_tree(node, depth=0):
    if depth > 12:
        raise ValueError("decision tree is too deep")
    if isinstance(node, str) and node in DECISIONS:
        lean, shen = DECISIONS[node]
        return ".leaf ." + lean, shen
    if (not isinstance(node, dict) or set(node) != {"if", "then", "else"}
            or not isinstance(node["if"], str) or node["if"] not in TESTS):
        raise ValueError("invalid first-order decision tree")
    lean_test, shen_test = TESTS[node["if"]]
    lean_yes, shen_yes = decision_tree(node["then"], depth + 1)
    lean_no, shen_no = decision_tree(node["else"], depth + 1)
    return (f".branch .{lean_test} ({lean_yes}) ({lean_no})",
            f"(if {shen_test} {shen_yes} {shen_no})")


def send_expr(node, kind, depth=0):
    """Render one typed environment/queue expression to both targets."""
    if depth > 12 or not isinstance(node, dict):
        raise ValueError("invalid send expression")
    base = "environment" if kind == "environment" else "queue"
    operation = "bind_message" if kind == "environment" else "append_message"
    if node == {"op": base}:
        return ".input", "Env" if kind == "environment" else "Queue"
    if set(node) != {"op", "tail"} or node["op"] != operation:
        raise ValueError("invalid typed send expression")
    lean_tail, shen_tail = send_expr(node["tail"], kind, depth + 1)
    if kind == "environment":
        return f".bindMessage ({lean_tail})", f"[[Name [atom Message]] | {shen_tail}]"
    return f".appendMessage ({lean_tail})", f"(append {shen_tail} [[signal 0 [atom Message]]])"


def receive_env(node, depth=0):
    if depth > 12 or not isinstance(node, dict):
        raise ValueError("invalid receive environment expression")
    if node == {"op": "environment"}:
        return ".input", "Env"
    if set(node) != {"op", "tail"} or node["op"] != "bind_selected":
        raise ValueError("invalid receive environment expression")
    lean_tail, shen_tail = receive_env(node["tail"], depth + 1)
    return f".bindSelected ({lean_tail})", f"[[Name Message] | {shen_tail}]"


def handle_mailbox(node, depth=0):
    if depth > 12 or not isinstance(node, dict):
        raise ValueError("invalid handle mailbox expression")
    if node == {"op": "mailbox"}:
        return ".input", "Mailbox"
    if set(node) != {"op", "tail"} or node["op"] != "append_message":
        raise ValueError("invalid handle mailbox expression")
    lean_tail, shen_tail = handle_mailbox(node["tail"], depth + 1)
    return f".appendMessage ({lean_tail})", f"(append {shen_tail} [Message])"


def basic_env(node, kind, pid=0, depth=0):
    if depth > 12 or not isinstance(node, dict):
        raise ValueError("invalid root environment expression")
    if node == {"op": "environment"}:
        return ".input", "Env"
    if kind == "self" and set(node) == {"op", "tail"} and node["op"] == "bind_pid":
        lean_tail, shen_tail = basic_env(node["tail"], kind, pid, depth + 1)
        return f".bindPid ({lean_tail})", f"[[Name [pid {pid}]] | {shen_tail}]"
    if (kind == "return" and set(node) == {"op", "name", "tail"} and node["op"] == "bind_result"
            and safe_atom(node["name"])):
        lean_tail, shen_tail = basic_env(node["tail"], kind, pid, depth + 1)
        name = json.dumps(node["name"])
        return f".bindResult {name} ({lean_tail})", f"[[{name} [atom Result]] | {shen_tail}]"
    raise ValueError("invalid typed root environment expression")


def safe_atom(value):
    return isinstance(value, str) and all(32 <= ord(char) < 127 and char not in '\\"' for char in value)


def render(spec):
    if set(spec) != {"version", "pick", "atom_goal", "decision", "decrement", "root_rules", "send_transform", "receive_transform", "handle_transform", "self_transform", "return_transform"} or spec["version"] != "single-root-replay-ops-v1":
        raise ValueError("invalid replay-ops specification")
    pick = spec["pick"]
    if set(pick) != {"cases", "default"} or pick["default"] != "missing":
        raise ValueError("invalid branch specification")
    cases = pick["cases"]
    if not isinstance(cases, list) or not cases or len(cases) > 8:
        raise ValueError("invalid branch cases")
    seen = set()
    for case in cases:
        if set(case) != {"index", "position"} or any(type(case[k]) is not int or not 0 <= case[k] <= 7 for k in case):
            raise ValueError("invalid branch case")
        if case["index"] in seen:
            raise ValueError("duplicate branch index")
        seen.add(case["index"])
    if spec["atom_goal"] != {"operation": "string_equal"}:
        raise ValueError("unsupported terminal comparison")

    if spec["decrement"] != {"operation": "nat_predecessor"}:
        raise ValueError("unsupported decrement")
    lean_tree, shen_tree = decision_tree(spec["decision"])
    rules = spec["root_rules"]
    required_rules = {"self", "send", "receive", "return", "handle"}
    if (not isinstance(rules, list) or len(rules) != len(required_rules)
            or any(not isinstance(rule, str) for rule in rules) or set(rules) != required_rules):
        raise ValueError("invalid root rule program")

    send = spec["send_transform"]
    if (not isinstance(send, dict) or set(send) != {"source", "target", "environment", "queue"}
            or any(type(send[k]) is not int or not 0 <= send[k] <= 7 for k in ("source", "target"))):
        raise ValueError("invalid send plan")
    lean_env, shen_env = send_expr(send["environment"], "environment")
    lean_queue, shen_queue = send_expr(send["queue"], "queue")
    receive = spec["receive_transform"]
    if (not isinstance(receive, dict)
            or set(receive) != {"receiver", "scan", "environment", "mailbox", "on_absent"}
            or type(receive["receiver"]) is not int or not 0 <= receive["receiver"] <= 7
            or receive["on_absent"] != "wait"):
        raise ValueError("invalid receive plan")
    scan = receive["scan"]
    if not isinstance(scan, dict) or set(scan) != {"op", "on_skip"} or scan["op"] != "first_equal" or scan["on_skip"] not in ("keep", "drop"):
        raise ValueError("invalid receive scan")
    lean_receive_env, shen_receive_env = receive_env(receive["environment"])
    if receive["mailbox"] not in ({"op": "original"}, {"op": "remaining"}):
        raise ValueError("invalid receive mailbox expression")
    mailbox_op = receive["mailbox"]["op"]
    shen_mailbox = "Mailbox" if mailbox_op == "original" else "Remaining"
    shen_skip = ("(crg.keep (crg.select More Pattern) Message)" if scan["on_skip"] == "keep"
                 else "(crg.select More Pattern)")
    handle = spec["handle_transform"]
    if (not isinstance(handle, dict)
            or set(handle) != {"receiver", "source", "queue", "mailbox", "on_empty"}
            or any(type(handle[k]) is not int or not 0 <= handle[k] <= 7 for k in ("receiver", "source"))
            or handle["on_empty"] != "wait"):
        raise ValueError("invalid handle plan")
    if handle["queue"] not in ({"op": "original"}, {"op": "remaining"}):
        raise ValueError("invalid handle queue expression")
    handle_queue_op = handle["queue"]["op"]
    shen_handle_queue = "Queue" if handle_queue_op == "remaining" else "[[signal 0 Message] | Queue]"
    lean_handle_mailbox, shen_handle_mailbox = handle_mailbox(handle["mailbox"])
    self_plan = spec["self_transform"]
    if (not isinstance(self_plan, dict) or set(self_plan) != {"process", "pid", "environment"}
            or any(type(self_plan[k]) is not int or not 0 <= self_plan[k] <= 7 for k in ("process", "pid"))):
        raise ValueError("invalid self plan")
    lean_self_env, shen_self_env = basic_env(self_plan["environment"], "self", self_plan["pid"])
    result = spec["return_transform"]
    if (not isinstance(result, dict) or set(result) != {"process", "environment", "queue", "mailbox", "value"}
            or type(result["process"]) is not int or not 0 <= result["process"] <= 7):
        raise ValueError("invalid return plan")
    lean_return_env, shen_return_env = basic_env(result["environment"], "return")
    if result["queue"] not in ({"op": "queue"}, {"op": "empty"}):
        raise ValueError("invalid return queue expression")
    if result["mailbox"] not in ({"op": "mailbox"}, {"op": "empty"}):
        raise ValueError("invalid return mailbox expression")
    queue_expr = ".input" if result["queue"]["op"] == "queue" else ".empty"
    mailbox_expr = ".input" if result["mailbox"]["op"] == "mailbox" else ".empty"
    shen_return_queue = "Queue" if result["queue"]["op"] == "queue" else "[]"
    shen_return_mailbox = "Mailbox" if result["mailbox"]["op"] == "mailbox" else "[]"
    if result["value"] == {"op": "result"}:
        lean_return_value, shen_return_value = ".input", "Result"
    elif (isinstance(result["value"], dict) and set(result["value"]) == {"op", "value"}
          and result["value"]["op"] == "atom" and safe_atom(result["value"]["value"])):
        lean_return_value = ".atom " + json.dumps(result["value"]["value"])
        shen_return_value = json.dumps(result["value"]["value"])
    else:
        raise ValueError("invalid return value expression")




    shen = "\\\\ Generated by Shen/scripts/generate_single_root_replay_ops.py; do not edit.\n(define crg.pick\n"
    lean = ("module\n\npublic import Lynx.Shen.ReplayDecision\npublic import Lynx.Shen.SendRuleSpec\npublic import Lynx.Shen.ReceiveRuleSpec\npublic import Lynx.Shen.HandleRuleSpec\npublic import Lynx.Shen.BasicRootRuleSpec\n\n/-! Generated by Shen/scripts/generate_single_root_replay_ops.py; do not edit. -/\n\n"
            "namespace Lynx.Shen.SingleRootReplayGenerated\n\n"
            "@[expose] public def pick {α : Type} (index : Nat) (items : List α) : Option α :=\n"
            "  match index, items with\n")
    for case in cases:
        index, position = case["index"], case["position"]
        shen_pattern = "[" + " ".join(["_"] * position + ["Item", "|", "_"]) + "]"
        lean_pattern = " :: ".join(["_"] * position + ["item", "_"])
        shen += f"  {index} {shen_pattern} -> [found Item]\n"
        lean += f"  | {index}, {lean_pattern} => some item\n"
    shen += "  _ _ -> missing)\n\n(define crg.atom-goal\n  Actual Expected -> (= Actual Expected))\n"
    shen += "\n(define crg.decision\n  Empty FuelPositive StepValid BranchFound EventMatches -> " + shen_tree + ")\n"
    shen += "\n(define crg.decrement\n  N -> (if (> N 0) (- N 1) 0))\n"
    rule_templates = {
        "self": f"""(define crg.root-self
  [configuration 1 [[process 0 Env [[self Name] | More] Queue Mailbox running]]] ->
    [[transition [self {self_plan["process"]}] [configuration 1 [[process 0 {shen_self_env} More Queue Mailbox running]]]]]
  _ -> [])
""",
        "send": f"""(define crg.root-send
  [configuration 1 [[process 0 Env [[send Name [literal [pid 0]] [literal [atom Message]]] | More] Queue Mailbox running]]] ->
    [[transition [send {send["source"]} {send["target"]} [atom Message]] [configuration 1
      [[process 0 {shen_env} More {shen_queue} Mailbox running]]]]]
  _ -> [])
""",
        "receive": f"""(define crg.select
  [] _ -> none
  [Message | More] Pattern ->
    (if (= Message Pattern) [selected Message More] {shen_skip}))
(define crg.keep
  none _ -> none
  [selected Message More] Skipped -> [selected Message [Skipped | More]])
(define crg.received
  [selected Message Remaining] Env Name More Queue Mailbox ->
    [[transition [receive {receive["receiver"]} Message] [configuration 1
      [[process 0 {shen_receive_env} More Queue {shen_mailbox} running]]]]]
  _ _ _ _ _ _ -> [])
(define crg.root-receive
  [configuration 1 [[process 0 Env [[receive Name [equals [literal [atom Pattern]]]] | More] Queue Mailbox running]]] ->
    (crg.received (crg.select Mailbox [atom Pattern]) Env Name More Queue Mailbox)
  _ -> [])
""",
        "return": f"""(define crg.root-return
  [configuration 1 [[process 0 Env [[return [literal [atom Result]]]] Queue Mailbox running]]] ->
    [[transition [exit {result["process"]} [atom {shen_return_value}]] [configuration 1
      [[process 0 {shen_return_env} [] {shen_return_queue} {shen_return_mailbox} [done [atom {shen_return_value}]]]]]]]
  _ -> [])
""",
        "handle": f"""(define crg.root-handle
  [configuration 1 [[process 0 Env Code [[signal 0 Message] | Queue] Mailbox running]]] ->
    [[transition [handle {handle["receiver"]} {handle["source"]} Message] [configuration 1
      [[process 0 Env Code {shen_handle_queue} {shen_handle_mailbox} running]]]]]
  _ -> [])
""",
    }
    for rule in rules:
        shen += "\n" + rule_templates[rule]
    expression = "[]"
    for rule in reversed(rules):
        expression = f"(append (crg.root-{rule} State) {expression})"
    shen += "\n(define crg.steps\n  State -> " + expression + ")\n"
    lean_rules = ["returnValue" if rule == "return" else rule for rule in rules]
    lean_rule_program = ", ".join("." + rule for rule in lean_rules)
    lean += ("  | _, _ => none\n\n@[expose] public def atomGoal (actual expected : String) : Bool :=\n"
             "  actual == expected\n\n@[expose] public def tree : Lynx.Shen.ReplayDecision.Tree :=\n  " + lean_tree +
             "\n\n@[expose] public def sendPlan : Lynx.Shen.SendRuleSpec.Plan :=\n"
             "  ⟨" + str(send["source"]) + ", " + str(send["target"]) + ", " + lean_env + ", " + lean_queue + "⟩\n"
             "\n@[expose] public def receivePlan : Lynx.Shen.ReceiveRuleSpec.Plan :=\n"
             "  ⟨" + str(receive["receiver"]) + ", ." + scan["on_skip"] + ", " + lean_receive_env + ", ." + mailbox_op + ", .wait⟩\n"
             "\n@[expose] public def handlePlan : Lynx.Shen.HandleRuleSpec.Plan :=\n"
             "  ⟨" + str(handle["receiver"]) + ", " + str(handle["source"]) + ", ." + handle_queue_op + ", " + lean_handle_mailbox + ", .wait⟩\n"
             "\n@[expose] public def selfPlan : Lynx.Shen.BasicRootRuleSpec.SelfPlan :=\n"
             "  ⟨" + str(self_plan["process"]) + ", " + str(self_plan["pid"]) + ", " + lean_self_env + "⟩\n"
             "\n@[expose] public def returnPlan : Lynx.Shen.BasicRootRuleSpec.ReturnPlan :=\n"
             "  ⟨" + str(result["process"]) + ", " + lean_return_env + ", " + queue_expr + ", " + mailbox_expr + ", " + lean_return_value + "⟩\n"
             "\n@[expose] public def rootRules : List Lynx.Shen.RootStepSpec.Rule := [" + lean_rule_program + "]\n"
             "\n@[expose] public def decision (input : Lynx.Shen.ReplayDecision.Inputs) : Lynx.Shen.ReplayDecision.Decision :=\n"
             "  Lynx.Shen.ReplayDecision.eval input tree\n\n@[expose] public def decrement (n : Nat) : Nat := n.pred\n"
             "\nend Lynx.Shen.SingleRootReplayGenerated\n")
    return shen, lean


def split_root_rules(source):
    """Separate loaded rule bodies so Lean can inspect exact source files."""
    start = source.index("(define crg.pick\n")
    end = source.index("\n\n", start) + 1
    pick = source[start:end]
    source = source[:start] + source[end:]
    start = source.index("(define crg.decision\n")
    end = source.index("\n\n", start) + 1
    decision = source[start:end]
    source = source[:start] + source[end:]
    helpers = {}
    for name in ("decrement", "atom-goal"):
        start = source.index("(define crg." + name + "\n")
        end = source.index("\n\n", start) + 1
        helpers[name] = source[start:end]
        source = source[:start] + source[end:]
    output = {}
    for name in ("self", "send", "return", "handle"):
        header = "(define crg.root-" + name + "\n"
        if source.count(header) != 1:
            raise ValueError("expected exactly one generated root rule")
        start = source.index(header)
        terminator = "\n  _ -> [])\n"
        end = source.index(terminator, start) + len(terminator)
        output[name] = source[start:end]
        source = source[:start] + source[end:]
    start = source.index("(define crg.select\n")
    marker = "(define crg.root-receive\n"
    receive_start = source.index(marker, start)
    end = source.index("\n  _ -> [])\n", receive_start) + len("\n  _ -> [])\n")
    receive_source = source[start:end]
    markers = ("(define crg.select\n", "(define crg.keep\n",
               "(define crg.received\n", "(define crg.root-receive\n")
    positions = [receive_source.index(marker) for marker in markers] + [len(receive_source)]
    receive = {name: receive_source[positions[i]:positions[i + 1]]
               for i, name in enumerate(("select", "keep", "received", "receive"))}
    source = source[:start] + source[end:]
    start = source.index("(define crg.steps\n")
    steps = source[start:]
    source = source[:start].rstrip() + "\n"
    return source, output["self"], output["send"], output["return"], output["handle"], receive, steps, pick, decision, helpers


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate specification key: {key}")
        result[key] = value
    return result


def main():
    spec = json.loads(SPEC.read_text(), object_pairs_hook=unique_object)
    shen, lean = render(spec)
    shen, self_rule, send_rule, return_rule, handle_rule, receive_rule, steps, pick, decision, helpers = split_root_rules(shen)
    outputs = [(SHEN, shen), (SHEN_SELF, self_rule), (SHEN_SEND, send_rule), (SHEN_RETURN, return_rule), (SHEN_HANDLE, handle_rule), *[(SHEN_RECEIVE[n], receive_rule[n]) for n in SHEN_RECEIVE], (SHEN_STEPS, steps), (SHEN_PICK, pick), (SHEN_DECISION, decision), (SHEN_DECREMENT, helpers["decrement"]), (SHEN_ATOM_GOAL, helpers["atom-goal"]), (LEAN, lean)]
    if sys.argv[1:] in (["--check"], ["--check-shen"]):
        if sys.argv[1:] == ["--check-shen"]:
            outputs = [(SHEN, shen), (SHEN_SELF, self_rule), (SHEN_SEND, send_rule), (SHEN_RETURN, return_rule), (SHEN_HANDLE, handle_rule), *[(SHEN_RECEIVE[n], receive_rule[n]) for n in SHEN_RECEIVE], (SHEN_STEPS, steps), (SHEN_PICK, pick), (SHEN_DECISION, decision), (SHEN_DECREMENT, helpers["decrement"]), (SHEN_ATOM_GOAL, helpers["atom-goal"])]
        stale = [str(path.relative_to(ROOT)) for path, content in outputs if not path.exists() or path.read_text() != content]
        if stale:
            raise SystemExit("stale replay operations: " + ", ".join(stale))
    elif not sys.argv[1:]:
        for path, content in outputs:
            path.write_text(content)
    else:
        raise SystemExit("usage: generate_single_root_replay_ops.py [--check|--check-shen]")


if __name__ == "__main__":
    main()
