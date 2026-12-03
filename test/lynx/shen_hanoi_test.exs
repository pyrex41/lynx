defmodule Lynx.ShenHanoiTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  test "the original Hanoi laws verify and their false mutations are rejected" do
    path = Path.expand("../../examples/svbench/recursive/hanoi.exs", __DIR__)
    source = File.read!(path)

    {output, status} = run_example(path)
    assert status == 0, output

    for {original, falsehood} <- [
          {"expects: hanoi(n) == apply_hanoi(n, 1, 3, 2)",
           "expects: hanoi(n) != apply_hanoi(n, 1, 3, 2)"},
          {"expects: hanoi(n) >= 0", "expects: hanoi(n) < 0"},
          {"expects: hanoi(n) >= n", "expects: hanoi(n) < n"}
        ] do
      assert length(:binary.matches(source, original)) == 1

      # Keep the copy beside the original: its certificate paths are relative
      # to __DIR__. The only source change is the false expected expression.
      copy =
        Path.join(
          Path.dirname(path),
          ".hanoi-mutation-#{System.unique_integer([:positive, :monotonic])}.exs"
        )

      on_exit(fn -> File.rm(copy) end)
      File.write!(copy, String.replace(source, original, falsehood))
      {output, status} = run_example(copy)
      assert status != 0, output
      assert output =~ "certificate does not prove the original Lynx theorem", output
    end
  end

  defp run_example(path) do
    System.cmd("mix", ["run", "--no-compile", path],
      env: [{"LYNX_BACKEND", "shen"}, {"LYNX_CACHE", "0"}],
      stderr_to_stdout: true
    )
  end
end
