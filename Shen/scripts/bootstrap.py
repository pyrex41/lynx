#!/usr/bin/env python3
"""Install the pinned Shen and Yggdrasil tools and locate Erlang/OTP 27.

Needs Python 3.10+, git, a C compiler, make and tar. Reuses existing OTP 27;
otherwise downloads official pinned Debian 13 amd64 packages and extracts them
locally (no root or system-package changes). Other platforms need OTP 27 first.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import tempfile
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parents[1]
LOCK = json.loads((ROOT / "toolchains.json").read_text())
TOOLS = ROOT / ".tools"


def run(*args, cwd=None, capture=False):
    result = subprocess.run([str(arg) for arg in args], cwd=cwd, check=True,
                            text=True, stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT if capture else None, timeout=300)
    return result.stdout if capture else None


def download(url, destination, expected):
    print(f"Downloading {destination.name}", flush=True)
    digest = hashlib.sha256()
    with urllib.request.urlopen(url, timeout=60) as response, destination.open("wb") as out:
        while chunk := response.read(1024 * 1024):
            digest.update(chunk)
            out.write(chunk)
    if digest.hexdigest() != expected:
        destination.unlink()
        raise RuntimeError(f"SHA-256 mismatch for {destination.name}")


def host_path():
    return Path(os.environ.get("ERLANG_SHEN_HOST", TOOLS / "shen-jit/build/shen-jit"))


def escript_path():
    return Path(os.environ.get("ERLANG_SHEN_ESCRIPT", TOOLS / "otp/bin/escript"))


def ygg_path():
    return Path(os.environ.get("ERLANG_SHEN_YGGDRASIL", TOOLS / "yggdrasil"))


def check_shen():
    path = host_path()
    version = run(path, "--version", capture=True).strip()
    expected = LOCK["shen_jit"]
    if not version.startswith(expected["kernel"] + " ") or f'"shen-jit" "{expected["version"]}"' not in version:
        raise RuntimeError(f"Expected Shen/JIT {expected['version']} kernel {expected['kernel']}; got {version}")
    print(f"Shen/JIT: {version}")


def check_otp(path=None):
    path = escript_path() if path is None else path
    with tempfile.TemporaryDirectory(prefix="erlang-shen-probe-") as temporary:
        probe = Path(temporary) / "probe.escript"
        probe.write_text('''#!/usr/bin/env escript
%%! +S 2:2
main(_) ->
    {module, compile} = code:ensure_loaded(compile),
    <<_:256>> = crypto:hash(sha256, <<"erlang-shen">>),
    true = erlang:function_exported(compile, noenv_file, 2),
    true = filelib:is_file(filename:join([code:lib_dir(compiler), "src", "core_parse.hrl"])),
    Release = erlang:system_info(otp_release),
    Erts = erlang:system_info(version),
    VersionPath = filename:join([code:root_dir(), "releases", Release, "OTP_VERSION"]),
    {ok, Version} = file:read_file(VersionPath),
    io:format("~s ~s ~s~n", [Release, Erts, string:trim(Version)]).
''')
        identity = run(path, probe, capture=True).strip()
    release, _, remaining = identity.partition(" ")
    erts, _, version = remaining.partition(" ")
    default = LOCK["erlang"]["tested_otp_release"]
    provided = LOCK["provided_beam"]
    if release != default:
        if (not os.environ.get("ERLANG_SHEN_ESCRIPT") or not os.environ.get("LYNX_SHEN_ELIXIR")
                or release != provided["otp_release"] or version != provided["otp_version"]):
            raise RuntimeError(f"Expected Erlang/OTP {default}, or explicit OTP {provided['otp_version']} "
                               f"with its Elixir override; got {identity}")
    elif erts != LOCK["erlang"]["tested_erts_version"]:
        raise RuntimeError(f"Expected Erlang/OTP {default} ERTS "
                           f"{LOCK['erlang']['tested_erts_version']}; got {identity}")
    print(f"Erlang/OTP: {version}")
    return release


def elixir_path():
    return Path(os.environ.get("LYNX_SHEN_ELIXIR", TOOLS / "elixir/bin/elixir"))


def elixir_env():
    env = os.environ.copy()
    env["PATH"] = str(escript_path().resolve().parent) + os.pathsep + env.get("PATH", "")
    env.setdefault("ERL_FLAGS", "+S 2:2")
    return env


def check_elixir(otp_release):
    result = subprocess.run([str(elixir_path()), "--version"], env=elixir_env(),
                            capture_output=True, text=True, check=True, timeout=30)
    pin = (LOCK["provided_beam"]["elixir_version"] if otp_release == LOCK["provided_beam"]["otp_release"]
           else LOCK["elixir"]["version"])
    if f"Elixir {pin} " not in result.stdout or not result.stdout.startswith(f"Erlang/OTP {otp_release} "):
        raise RuntimeError(f"Expected Elixir {pin} running on Erlang/OTP {otp_release}")
    print(result.stdout.strip())


def install_elixir(otp_release):
    if elixir_path().is_file() or os.environ.get("LYNX_SHEN_ELIXIR"):
        check_elixir(otp_release)
        return
    destination = TOOLS / "elixir"
    if destination.exists():
        raise RuntimeError("Incomplete .tools/elixir exists; move it before retrying")
    with tempfile.TemporaryDirectory(prefix="elixir-", dir=TOOLS) as temporary:
        temporary = Path(temporary)
        archive = temporary / "elixir.zip"
        pin = LOCK["elixir"]
        download(pin["url"], archive, pin["sha256"])
        tree = temporary / "elixir"
        with zipfile.ZipFile(archive) as bundle:
            bundle.extractall(tree)
        for executable in (tree / "bin").iterdir():
            if executable.is_file():
                executable.chmod(executable.stat().st_mode | 0o111)
        tree.rename(destination)
    check_elixir(otp_release)


def check_ygg():
    path = ygg_path()
    actual = run("git", "rev-parse", "HEAD", cwd=path, capture=True).strip()
    if actual != LOCK["yggdrasil"]["commit"]:
        raise RuntimeError("Yggdrasil revision differs from toolchains.json")
    run("git", "diff", "--exit-code", "HEAD", "--", "yggdrasil.shen", "builders", "KLambda", "Primitives",
        cwd=path, capture=True)
    print(f"Yggdrasil: {actual}")


def install_shen():
    if host_path().is_file() or os.environ.get("ERLANG_SHEN_HOST"):
        check_shen()
        return
    destination = TOOLS / "shen-jit"
    if destination.exists():
        raise RuntimeError("Incomplete .tools/shen-jit exists; move it before retrying")
    with tempfile.TemporaryDirectory(prefix="shen-", dir=TOOLS) as temporary:
        temporary = Path(temporary)
        archive = temporary / "shen-jit.tar.gz"
        pin = LOCK["shen_jit"]
        download(pin["url"], archive, pin["sha256"])
        source = temporary / "source"
        source.mkdir()
        run("tar", "-xzf", archive, "--strip-components=1", "-C", source)
        run("make", "-j", str(min(os.cpu_count() or 2, 4)), cwd=source)
        source.rename(destination)
    check_shen()


def install_ygg():
    if ygg_path().exists() or os.environ.get("ERLANG_SHEN_YGGDRASIL"):
        check_ygg()
        return
    with tempfile.TemporaryDirectory(prefix="ygg-", dir=TOOLS) as temporary:
        checkout = Path(temporary) / "checkout"
        run("git", "init", "--quiet", checkout)
        run("git", "remote", "add", "origin", LOCK["yggdrasil"]["url"], cwd=checkout)
        run("git", "fetch", "--depth=1", "origin", LOCK["yggdrasil"]["commit"], cwd=checkout)
        run("git", "checkout", "--quiet", "--detach", "FETCH_HEAD", cwd=checkout)
        checkout.rename(TOOLS / "yggdrasil")
    check_ygg()


def install_otp():
    if escript_path().is_file() or os.environ.get("ERLANG_SHEN_ESCRIPT"):
        return check_otp()
    system = shutil.which("escript")
    if system:
        try:
            otp_release = check_otp(Path(system))
        except (RuntimeError, subprocess.CalledProcessError):
            pass
        else:
            directory = TOOLS / "otp/bin"
            directory.mkdir(parents=True)
            for name in ("escript", "erl", "erlc"):
                executable = shutil.which(name)
                if executable:
                    (directory / name).symlink_to(Path(executable).resolve())
            return otp_release
    os_release = Path("/etc/os-release")
    distro = os_release.read_text() if os_release.exists() else ""
    debian_arch = {"x86_64": "amd64", "aarch64": "arm64"}.get(platform.machine())
    supported = (platform.system() == "Linux" and debian_arch is not None
                 and re.search(r'^ID=\"?debian\"?$', distro, re.M)
                 and re.search(r'^VERSION_ID=\"?13\"?$', distro, re.M))
    if not supported or not shutil.which("dpkg-deb"):
        raise RuntimeError("Install Erlang/OTP 27 (compiler, syntax_tools, crypto) and set "
                           "ERLANG_SHEN_ESCRIPT to its escript. Automatic OTP extraction supports Debian 13 amd64 and arm64.")
    destination = TOOLS / "otp-packages"
    if destination.exists() or (TOOLS / "otp").exists():
        raise RuntimeError("Incomplete local OTP installation exists; move it before retrying")
    pin = LOCK["erlang"][f"debian_13_{debian_arch}"]
    with tempfile.TemporaryDirectory(prefix="otp-", dir=TOOLS) as temporary:
        temporary = Path(temporary)
        tree = temporary / "root"
        tree.mkdir()
        for package in pin["packages"]:
            archive = temporary / Path(package["filename"]).name
            download(pin["base_url"] + package["filename"], archive, package["sha256"])
            run("dpkg-deb", "-x", archive, tree)
        tree.rename(destination)
    root = destination / "usr/lib/erlang"
    # Relocate only our extracted launchers; do not alter system Erlang files.
    for launcher in [root / "bin/erl", *root.glob("erts-*/bin/erl")]:
        contents = launcher.read_text()
        contents = re.sub(r"(?m)^(\s*)ROOTDIR=.*$",
                          lambda match: match[1] + "ROOTDIR=" + shlex.quote(str(root)), contents)
        launcher.write_text(contents)
    (TOOLS / "otp").symlink_to(root)
    return check_otp()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check existing tools without downloads or changes")
    args = parser.parse_args()
    try:
        if args.check:
            check_shen()
            otp_release = check_otp()
            check_ygg()
            check_elixir(otp_release)
        else:
            required = ("git", "cc", "make", "tar", "bash")
            missing = [name for name in required if not shutil.which(name)]
            if missing:
                raise RuntimeError("Install build tools first: " + ", ".join(missing))
            TOOLS.mkdir(exist_ok=True)
            otp_release = install_otp()
            install_shen()
            install_ygg()
            install_elixir(otp_release)
        print("Toolchain setup checked.")
    except (OSError, RuntimeError, subprocess.SubprocessError) as error:
        raise SystemExit(f"bootstrap: {error}") from error


if __name__ == "__main__":
    main()
