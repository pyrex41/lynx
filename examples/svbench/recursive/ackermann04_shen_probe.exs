ExUnit.start()

defmodule SVBench.AckermannTest do
  use ExUnit.Case, async: true
  use Lynx.Case, backend: :shen

  def ackermann(0, n), do: n + 1
  def ackermann(m, 0), do: ackermann(m - 1, 1)
  def ackermann(m, n), do: ackermann(m - 1, ackermann(m, n - 1))

  laws "Ackermann" do
    law ackermann04(m, n),
      requires: is_integer(m) and m >= 0 and is_integer(n) and n >= 0,
      expects: m < 2 or ackermann(m, n) >= 2 * n + 3,
      proof: File.read!(Path.expand("../../../Shen/proofs/svbench_ackermann04.sexp", __DIR__))
  end
end
