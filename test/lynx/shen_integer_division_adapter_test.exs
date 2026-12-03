defmodule Lynx.ShenIntegerDivisionAdapterTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen"
  end

  @tag :tmp_dir
  test "exported signed division contract and false sign mutation", context do
    [{_, beam}] =
      Code.compile_string("""
      defmodule LynxIntegerDivisionAdapterFixture do
        @compile :debug_info
        def requires(dividend, divisor),
          do: is_integer(dividend) and is_integer(divisor) and divisor !== 0
        def division_reconstructs(dividend, divisor),
          do: Integer.floor_div(dividend, divisor) * divisor + Integer.mod(dividend, divisor) === dividend
        def false_reconstruction(dividend, divisor),
          do: Integer.floor_div(dividend, divisor) * divisor + Integer.mod(dividend, divisor) === dividend + 1
        def division_contract(dividend, divisor) do
          division_reconstructs(dividend, divisor) and
            ceil_is_dual(dividend, divisor) and
            remainder_in_bounds(Integer.mod(dividend, divisor), divisor)
        end
        def ceil_is_dual(dividend, divisor),
          do: Integer.ceil_div(dividend, divisor) === -Integer.floor_div(-dividend, divisor)
        def remainder_in_bounds(remainder, divisor) do
          if divisor > 0 do
            remainder >= 0 and remainder < divisor
          else
            remainder > divisor and remainder <= 0
          end
        end
        def false_division_contract(dividend, divisor) do
          division_reconstructs(dividend, divisor) and
            ceil_is_dual(dividend, divisor) and
            if divisor > 0 do
              Integer.mod(dividend, divisor) <= 0 and Integer.mod(dividend, divisor) < divisor
            else
              Integer.mod(dividend, divisor) > divisor and Integer.mod(dividend, divisor) >= 0
            end
        end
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

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "floor")
      )

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)

    false_law = %{
      law
      | name: {:false_floor_nonnegative, [Lynx.var(:dividend), Lynx.var(:divisor)]},
        ensures: :false_floor_nonnegative
    }

    rejected =
      Lynx.verify(beam, [false_law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "false-floor")
      )

    assert Enum.any?(rejected, &(&1.status == :error)), inspect(rejected, pretty: true)

    negative = ~s|(cases-remainder-bound "dividend" "divisor" "0" (normalize) (normalize))|
    nonnegative = ~s|(cases-integer-bound "dividend" "1" (normalize) (cases-remainder-bound "dividend" "divisor" "1" (normalize) (normalize)))|
    split = ~s|(cases-integer-sign "dividend" #{negative} #{nonnegative})|

    reconstruct = %{
      law
      | name: {:division_reconstructs, [Lynx.var(:dividend), Lynx.var(:divisor)]},
        ensures: :division_reconstructs,
        proof:
          ~s|(cases-integer "dividend" (cases-integer "divisor" (cases-integer-bound "divisor" "0" #{split} (cases-integer-bound "divisor" "1" (vacuous) #{split})) (vacuous)) (vacuous))|
    }

    reconstruction =
      Lynx.verify(beam, [reconstruct],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "reconstruct")
      )

    assert Enum.all?(reconstruction, &(&1.status == :ok)), inspect(reconstruction, pretty: true)

    false_reconstruction = %{
      reconstruct
      | name: {:false_reconstruction, [Lynx.var(:dividend), Lynx.var(:divisor)]},
        ensures: :false_reconstruction
    }

    rejected_reconstruction =
      Lynx.verify(beam, [false_reconstruction],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "false-reconstruct")
      )

    assert Enum.any?(rejected_reconstruction, &(&1.status == :error))

    mismatched = %{
      reconstruct
      | proof:
          String.replace(
            reconstruct.proof,
            ~s|(cases-remainder-bound "dividend" "divisor"|,
            ~s|(cases-remainder-bound "divisor" "dividend"|
          )
    }

    rejected_mismatch =
      Lynx.verify(beam, [mismatched],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "mismatched")
      )

    assert Enum.any?(rejected_mismatch, &(&1.status == :error))
    contract = %{reconstruct |
      name: {:signed_division_contract, [Lynx.var(:dividend), Lynx.var(:divisor)]},
      ensures: :division_contract}
    contract_result = Lynx.verify(beam, [contract], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "contract"))
    assert Enum.all?(contract_result, &(&1.status == :ok)), inspect(contract_result, pretty: true)
    false_contract = %{contract |
      name: {:false_sign_contract, [Lynx.var(:dividend), Lynx.var(:divisor)]},
      ensures: :false_division_contract}
    rejected_sign = Lynx.verify(beam, [false_contract], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "false-sign"))
    assert Enum.any?(rejected_sign, &(&1.status == :error)), inspect(rejected_sign, pretty: true)
  end
end
