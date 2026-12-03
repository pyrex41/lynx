defmodule Lynx.ShenSVBenchFibonacciTest do
  use ExUnit.Case, async: false

  @tag skip: System.get_env("LYNX_BACKEND") != "shen"
  test "a checked certificate proves the original recursive Fibonacci assertion" do
    {_, beam} = Lynx.Support.SVBenchFibonacciFixture.compile()
    proof = proof()

    reports = Lynx.Support.SVBenchFibonacciFixture.verify(beam, proof)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  @tag skip: System.get_env("LYNX_BACKEND") != "shen"
  test "the same certificate rejects a false recursive Fibonacci mutation" do
    {_, beam} = Lynx.Support.SVBenchFibonacciFixture.compile(broken: true)

    reports = Lynx.Support.SVBenchFibonacciFixture.verify(beam, proof())
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end

  defp proof do
    Path.expand("../../Shen/proofs/svbench_fibonacci02.sexp", __DIR__)
    |> File.read!()
  end
end
