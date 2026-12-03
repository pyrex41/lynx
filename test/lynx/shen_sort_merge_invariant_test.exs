defmodule Lynx.ShenSortMergeInvariantTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "OTP merge preserves equal-head multiplicity and the duplicate-run sort contract", context do
    [{module, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenSortMergeInvariant do
        @compile :debug_info
        def merge_singletons(x), do: :lists.merge([x], [x])
        def merge_singletons_drops_duplicate(x), do: merge_singletons(x) === [x]
        def sort_duplicate_run(x), do: :lists.sort([x, x])
        def sort_duplicate_run_holds(x), do: sort_duplicate_run(x) === [x, x]
        # The [x, x], value=x slice of sort_contract_holds: sortedness,
        # multiplicity preservation, and idempotence are all checked.
        def sort_contract_holds_duplicate_run(x) do
          result = :lists.sort([x, x])
          sorted(result) and multiplicity(result, x) === multiplicity([x, x], x) and
            :lists.sort(result) === result
        end
        def sort_contract_holds_duplicate_run_mutated(x) do
          result = :lists.sort([x, x])
          sorted(result) and multiplicity(result, x) === 1 and :lists.sort(result) === result
        end
        defp sorted([]), do: true
        defp sorted([_]), do: true
        defp sorted([left, right | tail]), do: left <= right and sorted([right | tail])
        defp multiplicity([], _value), do: 0
        defp multiplicity([head | tail], value),
          do: if(head === value, do: 1, else: 0) + multiplicity(tail, value)
        def requires(x), do: is_integer(x)
        def ensures(x), do: merge_singletons(x) === [x, x]
      end
      """)

    opts = [
      backend: :shen,
      cache: false,
      debug_dir: Path.join(context.tmp_dir, "merge-head-order")
    ]

    # Exact scope: x is any integer, but both merge runs contain only x.
    # This is a symbolic equality/multiplicity invariant, not list unrolling.
    law = %{
      name: {:merge_singletons_in_order, [Lynx.var(:x)]},
      requires: :requires,
      ensures: :ensures,
      proof: ~s|(cases-integer "x" (normalize) (vacuous))|
    }
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    sort_law = %{
      name: {:sort_duplicate_run_holds, [Lynx.var(:x)]},
      requires: :requires,
      ensures: :sort_duplicate_run_holds,
      proof: ~s|(cases-integer "x" (normalize) (vacuous))|
    }
    sort_reports = Lynx.verify(beam, [sort_law], opts)
    assert Enum.all?(sort_reports, &(&1.status == :ok)), inspect(sort_reports, pretty: true)

    contract_law = %{
      name: {:sort_contract_holds_duplicate_run, [Lynx.var(:x)]},
      requires: :requires,
      ensures: :sort_contract_holds_duplicate_run,
      proof: ~s|(cases-integer "x" (normalize) (vacuous))|
    }
    contract_reports = Lynx.verify(beam, [contract_law], opts)
    assert Enum.all?(contract_reports, &(&1.status == :ok)), inspect(contract_reports, pretty: true)

    # A cutoff is accepted only as inert syntax by the validator. It cannot
    # supply a value to the evaluator or prove a theorem when injected into a
    # function body.
    request =
      context.tmp_dir
      |> Path.join("merge-head-order/request.json")
      |> File.read!()
      |> JSON.decode!()

    otp_lists = Enum.find(request["files"], &(&1["module"] == "Erlang.lists"))
    merge_workers =
      for %{"kind" => "mutual", "defs" => defs} <- otp_lists["contents"],
          definition <- defs,
          definition["name"] in ["merge2_1", "merge2_2"],
          do: definition["name"]

    assert Enum.sort(Enum.uniq(merge_workers)) == ["merge2_1", "merge2_2"]

    tampered =
      update_in(request["files"], fn files ->
        Enum.map(files, fn file ->
          if file["module"] == "Elixir.Lynx.ShenSortMergeInvariant" do
            update_in(file["contents"], fn contents ->
              Enum.map(contents, fn
                %{"kind" => "def", "name" => "sort_contract_holds_duplicate_run"} = definition ->
                  Map.put(definition, "body", %{"kind" => "cutoff", "span" => []})

                declaration ->
                  declaration
              end)
            end)
          else
            file
          end
        end)
      end)
      |> Map.put("debug_dir", Path.join(context.tmp_dir, "cutoff-injected"))

    cutoff_reports = Lynx.Shen.runner!(Path.join(File.cwd!(), "Shen"), tampered)
    assert Enum.any?(cutoff_reports, &(&1["status"] == "error")), inspect(cutoff_reports, pretty: true)

    false_contract_law = %{
      contract_law
      | name: {:sort_contract_holds_duplicate_run_mutated, [Lynx.var(:x)]},
        ensures: :sort_contract_holds_duplicate_run_mutated
    }
    false_contract_reports = Lynx.verify(beam, [false_contract_law], opts)
    assert Enum.any?(false_contract_reports, &(&1.status == :error)),
           inspect(false_contract_reports, pretty: true)

    assert apply(module, :merge_singletons, [9]) == [9, 9]
    assert apply(module, :merge_singletons_drops_duplicate, [9]) == false
    assert apply(module, :sort_duplicate_run_holds, [9])
    assert apply(module, :sort_contract_holds_duplicate_run, [9])
    refute apply(module, :sort_contract_holds_duplicate_run_mutated, [9])

    false_law = %{
      law
      | name: {:merge_singletons_drops_duplicate, [Lynx.var(:x)]},
        ensures: :merge_singletons_drops_duplicate
    }
    false_reports = Lynx.verify(beam, [false_law], opts)
    assert Enum.any?(false_reports, &(&1.status == :error)), inspect(false_reports, pretty: true)
  end
end
