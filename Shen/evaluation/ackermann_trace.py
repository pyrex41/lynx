"""Scratch-only trace of the first failed recursive derivation."""
from pathlib import Path
import os
import subprocess

path = Path("Shen/shen/return_judgment.shen")
if not str(Path.cwd()).startswith("/tmp/teams-"):
    raise SystemExit("Run only in the pinned wrapper's disposable container copy.")
text = path.read_text()
needle = "(define sj.derive-scoped\n"
wrapper = """
(set *ack-trace-recorded* false)
(define sj.derive-scoped
  Files Allowed Refinements Context Facts Goal Proof ->
    (let Result (sj.derive-scoped-inner Files Allowed Refinements Context Facts Goal Proof)
      (if (or Result (value *ack-trace-recorded*)) Result
        (do (set *ack-trace-recorded* true)
          (let Stream (open "/tmp/lynx-ack-first-failure" out)
            (do (pr (make-string "Goal: ~S~%Proof: ~S~%Refinements: ~S~%Context: ~S~%Facts: ~S~%"
                   Goal Proof Refinements Context Facts) Stream)
              (close Stream)))
          Result))))

(define sj.derive-scoped-inner
"""
assert text.count(needle) == 1
path.write_text(text.replace(needle, wrapper))
env = dict(os.environ, LYNX_BACKEND="shen", MIX_ENV="test")
trace = Path("/tmp/lynx-ack-first-failure")
trace.unlink(missing_ok=True)
subprocess.run(["mix", "run", "examples/svbench/recursive/ackermann_shen_probe.exs"], env=env)
if trace.exists():
    print(trace.read_text())
