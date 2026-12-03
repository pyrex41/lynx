defmodule Lynx.ShenFibonacci03Test do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  test "the original Fibonacci laws verify and false bounds are rejected" do
    path = Path.expand("../../examples/svbench/recursive/fibonacci.exs", __DIR__)
    source = File.read!(path)
    {output, status} = run_example(path)
    assert status == 0, output

    for {original, falsehood} <- [
          {"expects: fibonacci(x) >= x - 1", "expects: fibonacci(x) >= x"},
          {"expects: x < 9 or fibonacci(x) >= 34", "expects: x < 9 or fibonacci(x) > 34"}
        ] do
      assert length(:binary.matches(source, original)) == 1

      # Preserve the original __DIR__ so its certificate paths remain unchanged.
      copy =
        Path.join(
          Path.dirname(path),
          ".fibonacci-mutation-#{System.pid()}-#{System.unique_integer([:positive])}.exs"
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
