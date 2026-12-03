defmodule Lynx.ShenIntegerDivisionAdapterTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen"
  end

  @tag :tmp_dir
  test "exported signed division contract and false sign mutation", context do
    source = Path.expand("../../examples/elixir/integer.exs", __DIR__)
    {:__block__, _, declarations} = Code.string_to_quoted!(File.read!(source), file: source)

    {:defmodule, _, [_, [do: {:__block__, _, body}]]} =
      Enum.find(
        declarations,
        &match?({:defmodule, _, [{:__aliases__, _, [:IntegerSignedDivisionProofsTest]}, _]}, &1)
      )

    helpers =
      for {:def, _, [{name, _, _}, _]} = helper <- body,
          name in [
            :division_contract,
            :division_reconstructs,
            :ceil_is_dual,
            :remainder_in_bounds
          ],
          do: helper

    {:laws, _, ["Integer division", [do: {:law, _, [_, original]}]]} =
      Enum.find(body, &match?({:laws, _, ["Integer division", _]}, &1))

    assumes = Keyword.fetch!(original, :requires)
    expects = Keyword.fetch!(original, :expects)

    [{fixture, beam}] =
      Code.compile_string("""
      defmodule LynxIntegerDivisionAdapterFixture do
        @compile :debug_info
        def requires(dividend, divisor), do: #{Macro.to_string(assumes)}
        def original_ensures(dividend, divisor), do: #{Macro.to_string(expects)}
        #{Macro.to_string({:__block__, [], helpers})}
        def false_reconstruction(dividend, divisor),
          do: Integer.floor_div(dividend, divisor) * divisor + Integer.mod(dividend, divisor) === dividend + 1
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

    reconstruct = %{
      law
      | name: {:division_reconstructs, [Lynx.var(:dividend), Lynx.var(:divisor)]},
        ensures: :division_reconstructs,
        proof: File.read!(Path.expand("../../Shen/proofs/integer_signed_division.sexp", __DIR__))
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

    if function_exported?(Code.ensure_loaded!(Integer), :ceil_div, 2) do
      assert apply(fixture, :requires, [-5, 3])
      assert apply(fixture, :original_ensures, [-5, 3])
      refute apply(fixture, :false_division_contract, [-5, 3])

      contract = %{
        reconstruct
        | name: {:signed_division_contract, [Lynx.var(:dividend), Lynx.var(:divisor)]},
          ensures: :original_ensures
      }

      contract_result =
        Lynx.verify(beam, [contract],
          backend: :shen,
          cache: false,
          debug_dir: Path.join(context.tmp_dir, "contract")
        )

      assert contract_result != [] and Enum.all?(contract_result, &(&1.status == :ok)),
             inspect(contract_result, pretty: true)

      false_contract = %{
        contract
        | name: {:false_sign_contract, [Lynx.var(:dividend), Lynx.var(:divisor)]},
          ensures: :false_division_contract
      }

      rejected_sign =
        Lynx.verify(beam, [false_contract],
          backend: :shen,
          cache: false,
          debug_dir: Path.join(context.tmp_dir, "false-sign")
        )

      assert Enum.any?(rejected_sign, &(&1.status == :error)),
             inspect(rejected_sign, pretty: true)
    end
  end
end
