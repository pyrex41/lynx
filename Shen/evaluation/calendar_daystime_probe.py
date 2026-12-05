#!/usr/bin/env python3
"""Accept the original seconds_to_daystime round trip, then reject one false mutation."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/otp/calendar.exs"
CERT = ROOT / "Shen/proofs/otp_calendar_daystime_roundtrip.sexp"
EXPECT = "daystime_roundtrips(seconds)"
MUTANT = "daystime_roundtrips(seconds + 1)"
HELPERS = '''  def valid_time({h, m, s}) do
    is_integer(h) and h >= 0 and h < 24 and
      is_integer(m) and m >= 0 and m < 60 and
      is_integer(s) and s >= 0 and s < 60
  end

  def daystime_roundtrips(seconds) do
    {days, time} = :calendar.seconds_to_daystime(seconds)
    valid_time(time) and days * 86400 + :calendar.time_to_seconds(time) === seconds
  end
'''


def shen_env():
    env = dict(os.environ, LYNX_BACKEND="shen", LYNX_CACHE="0", LYNX_DEBUG="shen")
    env.pop("LYNX_SHEN_CHECKER", None)
    return env


def law_source(expects):
    return f'''ExUnit.start()
defmodule CalendarProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case, backend: :shen
{HELPERS}
  laws "calendar" do
    law seconds_to_daystime_roundtrips(seconds),
      requires: is_integer(seconds),
      expects: {expects},
      proof: File.read!({json.dumps(str(CERT))})
  end
end
'''


def run_mix(path, env):
    return subprocess.run(
        ["mix", "run", str(path)],
        cwd=ROOT,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )


def check_otp(env):
    script = r'''
samples = [-86401, -86400, -1, 0, 1, 86399, 86400, 86401]
original = fn seconds ->
  {days, time} = :calendar.seconds_to_daystime(seconds)
  h = elem(time, 0)
  m = elem(time, 1)
  s = elem(time, 2)
  valid = is_integer(h) and h >= 0 and h < 24 and
    is_integer(m) and m >= 0 and m < 60 and
    is_integer(s) and s >= 0 and s < 60
  valid and days * 86400 + :calendar.time_to_seconds(time) === seconds
end
Enum.each(samples, fn seconds ->
  unless original.(seconds), do: raise "original failed for #{seconds}"
  if original.(seconds + 1) == original.(seconds) and seconds == 0, do: :ok
  {days, time} = :calendar.seconds_to_daystime(seconds)
  mutated = days * 86400 + :calendar.time_to_seconds(time) === seconds + 1
  if mutated, do: raise "mutation was not false for #{seconds}"
end)
{days, _} = :calendar.seconds_to_daystime(-1)
unless days < 0, do: raise "negative day was dropped"
IO.puts("OTP: original true and mutation false, including a negative day")
'''
    # The mutation compared by the law is daystime_roundtrips(seconds + 1),
    # i.e. the round trip of a different input, which is still true.
    # Reject a change of the equality itself: result === seconds + 1.
    result = subprocess.run(
        ["elixir", "-e", script],
        cwd=ROOT,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if result.returncode:
        print(result.stdout)
        raise SystemExit("OTP mutation check failed")
    print(result.stdout.strip(), flush=True)


def main():
    source = SOURCE.read_text()
    if HELPERS not in source or f"expects: {EXPECT}" not in source:
        raise SystemExit("original calendar law text changed")
    if "seconds_to_daystime_roundtrips(seconds)" not in source:
        raise SystemExit("original law name missing")
    env = shen_env()
    with tempfile.TemporaryDirectory(prefix="daystime-") as tmp:
        path = Path(tmp) / "daystime.exs"
        path.write_text(law_source(EXPECT))
        result = run_mix(path, env)
        print("original", "rejected" if result.returncode else "accepted", flush=True)
        if result.returncode:
            print(result.stdout[-4000:])
            raise SystemExit("original must pass before checking the mutation")
        check_otp(env)
        path.write_text(law_source(
            "elem(:calendar.seconds_to_daystime(seconds), 0) * 86400 + "
            ":calendar.time_to_seconds(elem(:calendar.seconds_to_daystime(seconds), 1)) === seconds + 1"
        ))
        result = run_mix(path, env)
        print("false mutation", "rejected" if result.returncode else "accepted", flush=True)
        if (not result.returncode or
                "certificate does not prove the original Lynx theorem" not in result.stdout):
            print(result.stdout[-4000:])
            raise SystemExit("mutation was not rejected by the checker")


if __name__ == "__main__":
    main()
