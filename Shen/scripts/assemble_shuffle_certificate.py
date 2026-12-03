"""Assemble the original short-shuffle certificate from its checked branches."""
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
scripts = root / "Shen/scripts"
debug, output = sys.argv[1:]

def emit(script, *args):
    return json.loads(subprocess.check_output(
        [sys.executable, str(scripts / script), debug, *args, "--emit"],
        cwd=root, text=True,
    ))

nil = emit("compose_shuffle_nil.py")["proof"]
singleton = emit("compose_shuffle_nil.py", "singleton")["proof"]
other = emit("compose_shuffle_exclusions.py")
pure = '[["Erlang.rand" "shuffle_init_bitstream" 2] ["Erlang.rand" "shuffle_init_bitstream" 4] ["Erlang.erlang" "bsr" 2] ["Erlang.erlang" "band" 2]]'
dispatch = '[["Erlang.rand" "seed_s" 2] ["Erlang.rand" "shuffle_s" 2]]'
short_pure = '[["Elixir.RandProofsTest" "at_most_one" 1]]'
def gate(proof, p=pure, d=dispatch):
    return f'[apply-returns-checked {p} {d} {proof}]'
nonlist = gate(other["nonlist"], short_pure, "[]")
long = gate(other["long"], short_pure, "[]")
improper = gate(other["improper"], short_pure, "[]")
cert = (f'[cases-list "list" "head" "tail" {gate(nil)} '
        f'[cases-list "tail" "second" "rest" {gate(singleton)} {long} {improper}] '
        f'{nonlist}]')
# The Lynx proof source uses parenthesized lists.
Path(output).write_text(cert.replace("[", "(").replace("]", ")") + "\n")
