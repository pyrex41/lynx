"""Acceptance checks for the OTP identity gate used by the clean bootstrap."""

import importlib.util
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("shen_bootstrap", ROOT / "Shen/scripts/bootstrap.py")
bootstrap = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(bootstrap)


class BootstrapOtpTests(unittest.TestCase):
    def escript(self, directory, identity):
        executable = Path(directory) / "escript"
        # check_otp passes its probe as an argument; this stub returns the identity
        # that probe would report, without relying on a host Erlang installation.
        executable.write_text(f"#!/bin/sh\necho '{identity}'\n")
        executable.chmod(0o755)
        return executable

    def check_with(self, executable, identity, extra_env=None):
        executable = self.escript(executable, identity)
        env = {"PATH": "/usr/bin:/bin", "ERLANG_SHEN_ESCRIPT": str(executable)}
        env.update(extra_env or {})
        with patch.dict(os.environ, env, clear=True):
            return bootstrap.check_otp(executable)

    def test_accepts_only_the_pinned_host_erts(self):
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(
                self.check_with(directory, "27 15.2.7 27.3.4.1"),
                "27",
            )

    def test_rejects_an_unpinned_host_erts(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(RuntimeError, "Expected Erlang/OTP 27 ERTS 15.2.7"):
                self.check_with(directory, "27 15.2.8 27.3.4.1")

    def test_accepts_the_explicit_otp_29_elixir_pair_without_erts_pin(self):
        with tempfile.TemporaryDirectory() as directory:
            identity = "29 16.1.2 29.1.2"
            with self.assertRaisesRegex(RuntimeError, "explicit OTP"):
                self.check_with(directory, identity)
            self.assertEqual(
                self.check_with(directory, identity, {"LYNX_SHEN_ELIXIR": "/tools/elixir"}),
                "29",
            )


if __name__ == "__main__":
    unittest.main()
