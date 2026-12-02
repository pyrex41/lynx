#!/usr/bin/env python3
"""Force kernel checking of the loaded rule sources, including mutations.

Lake does not track include_str input files, so this audit invokes lean directly.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "Lean"
MODULE = Path("Lean/Lynx/Shen/GeneratedShenSource.lean")
RULES = ("single_root_replay_self.shen", "single_root_replay_return.shen",
         "single_root_replay_send.shen", "single_root_replay_handle.shen")


def check(path: Path, success: bool) -> None:
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=LEAN,
                            text=True, capture_output=True)
    if (result.returncode == 0) != success:
        raise RuntimeError(f"unexpected Lean result for {path}:\n{result.stdout}{result.stderr}")


def main() -> None:
    check(ROOT / MODULE, True)
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / MODULE.parent).mkdir(parents=True)
        target = root / MODULE
        shutil.copyfile(ROOT / MODULE, target)
        rules = root / "Shen/shen"
        rules.mkdir(parents=True)
        for name in RULES:
            shutil.copyfile(ROOT / "Shen/shen" / name, rules / name)
        check(target, True)
        for name, before, after in ((RULES[0], "[self 0]", "[send 0]"),
                                    (RULES[1], "[exit 0", "[self 0"),
                                    (RULES[2], "[pid 0]", "[pid 1]"),
                                    (RULES[2], "[process 0", "[process 1"),
                                    (RULES[2], "(append Queue", "(append []"),
                                    (RULES[3], "[signal 0", "[signal 1"),
                                    (RULES[3], "(append Mailbox", "(append []"),
                                    (RULES[3], "_ -> []", "_ -> [bad]")):
            path = rules / name
            original = path.read_text()
            assert before in original
            path.write_text(original.replace(before, after, 1))
            check(target, False)
            path.write_text(original)
    print("kernel checked all four loaded rules; all eight source mutations rejected")


if __name__ == "__main__":
    main()
