defmodule Lynx.ShenIntegerDivisionAdapterTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen"
  end

  @tag :tmp_dir
  test "exported floor agrees with truncation for nonnegative operands", context do
    [{_, beam}] =
      Code.compile_string("""
      defmodule LynxIntegerDivisionAdapterFixture do
        @compile :debug_info
        def requires(dividend, divisor),
          do: is_integer(dividend) and is_integer(divisor) and divisor !== 0
        def division_reconstructs(dividend, divisor),
          do: Integer.floor_div(dividend, divisor) * divisor + Integer.mod(dividend, divisor) === dividend
        def floor_nonnegative(dividend, divisor) do
          if dividend >= 0 and divisor > 0 do
            Integer.floor_div(dividend, divisor) === div(dividend, divisor)
          else
            true
          end
        end
        def false_floor_nonnegative(dividend, divisor) do
          if dividend >= 0 and divisor > 0 do
            Integer.floor_div(dividend, divisor) === div(dividend, divisor) + 1
          else
            true
          end
        end
      end
      """)

    branch = ~s|(cases-integer-sign "dividend" (normalize) (normalize))|
    proof =
      ~s|(cases-integer "dividend" (cases-integer "divisor" (cases-integer-bound "divisor" "0" #{branch} (cases-integer-bound "divisor" "1" (vacuous) #{branch})) (vacuous)) (vacuous))|

    law = %{
      name: {:floor_nonnegative, [Lynx.var(:dividend), Lynx.var(:divisor)]},
      requires: :requires,
      ensures: :floor_nonnegative,
      proof: proof
    }

    reports = Lynx.verify(beam, [law], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "floor"))
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    false_law = %{law | name: {:false_floor_nonnegative, [Lynx.var(:dividend), Lynx.var(:divisor)]},
      ensures: :false_floor_nonnegative}
    rejected = Lynx.verify(beam, [false_law], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "false-floor"))
    assert Enum.any?(rejected, &(&1.status == :error)), inspect(rejected, pretty: true)
  end
end
