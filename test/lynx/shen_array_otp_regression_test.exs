defmodule Lynx.ShenArrayOtpRegressionTest do
  use ExUnit.Case, async: true

  # Exercise the same partial-correctness contract as examples/otp/array.exs
  # against the installed OTP implementation, not a replacement array model.
  defp contract(index, first, last, array) do
    written = :array.set(index, first, array)

    :array.get(index, written) === first and
      :array.size(written) === max(:array.size(array), index + 1) and
      :array.set(index, last, written) === :array.set(index, last, array)
  end

  test "actual OTP updates preserve readback, size and overwrite across array shapes" do
    empty = :array.new(default: :missing)
    fixed = :array.new(33, fixed: true, default: {:absent, 0})
    populated = :array.set(16, :sixteen, :array.set(0, :zero, empty))
    sparse = :array.set(4097, :distant, empty)

    cases = [
      {0, :first, :last, empty},
      {15, :first, :missing, empty},
      {16, {:first, 1}, {:last, 2}, empty},
      {256, :first, :last, empty},
      {0, :first, :last, populated},
      {15, :first, :last, populated},
      {16, :first, :last, populated},
      {17, :first, :last, populated},
      {0, :first, :last, sparse},
      {4097, :missing, :last, sparse},
      {8192, :first, :last, sparse},
      {0, :first, :last, fixed},
      {32, {:absent, 0}, :last, fixed}
    ]

    for {index, first, last, array} <- cases do
      assert contract(index, first, last, array), "contract failed at index #{index}"
    end

    assert :array.get(1, sparse) === :missing
    assert :array.get(4097, sparse) === :distant
    assert :array.size(sparse) === 4098
    assert :array.is_fix(fixed)
  end

  test "fixed out-of-range and invalid indices fail the precondition" do
    fixed = :array.new(2, fixed: true)

    for {index, array} <- [{-1, fixed}, {2, fixed}, {:bad, fixed}, {-1, :array.new()}] do
      assert_raise ArgumentError, fn -> :array.set(index, :value, array) end
    end
  end

  test "the wrong readback mutation is detected by OTP" do
    array = :array.new(default: :missing)
    written = :array.set(16, :value, array)
    refute :array.get(16, written) === :missing
    assert contract(16, :value, :last, array)
  end
end
