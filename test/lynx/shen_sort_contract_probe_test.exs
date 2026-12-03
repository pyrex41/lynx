defmodule Lynx.ShenSortContractProbeTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "capture the existing lists sort contract for a checked certificate", context do
    [{module, beam}] = Code.compile_string("""
    defmodule Lynx.ShenSortContractSource do
      @compile :debug_info
      defp proper_list([]), do: true
      defp proper_list([_ | tail]), do: proper_list(tail)
      defp proper_list(_), do: false
      defp sorted([]), do: true
      defp sorted([_]), do: true
      defp sorted([left, right | tail]), do: left <= right and sorted([right | tail])
      defp multiplicity([], _value), do: 0
      defp multiplicity([head | tail], value),
        do: if(head === value, do: 1, else: 0) + multiplicity(tail, value)
      def sort_contract(list, value) do
        result = :lists.sort(list)
        sorted(result) and multiplicity(result, value) === multiplicity(list, value) and
          :lists.sort(result) === result
      end
      def enum_sort_contract(list, value) do
        result = Enum.sort(list)
        sorted(result) and multiplicity(result, value) === multiplicity(list, value) and
          Enum.sort(result) === result
      end
      def unquote(:"sort_contract_holds:requires")(list, _value), do: proper_list(list)
      def unquote(:"sort_contract_holds:ensures")(list, value),
        do: sort_contract(list, value) and enum_sort_contract(list, value)
      def unquote(:"sort_contract_holds:mutated_ensures")(_list, _value), do: false
    end
    """)

    input = [3, 1, 3, 2]
    assert apply(module, :sort_contract, [input, 3])
    assert apply(module, :enum_sort_contract, [input, 3])
    refute apply(module, :"sort_contract_holds:mutated_ensures", [input, 3])

    law = %{
      name: {:sort_contract_holds, [Lynx.var(:list), Lynx.var(:value)]},
      requires: :"sort_contract_holds:requires",
      ensures: :"sort_contract_holds:ensures",
      proof: "(vacuous)"
    }

    reports = Lynx.verify(beam, [law],
      backend: :shen,
      cache: false,
      cutoffs: [{Enum, :sort, 2}],
      debug_dir: Path.join(context.tmp_dir, "sort-contract")
    )

    assert File.exists?(Path.join(context.tmp_dir, "sort-contract/request.json"))
    assert Enum.any?(reports, fn report ->
      Enum.any?(report.diagnostics, &String.contains?(&1.message, "certificate does not prove"))
    end)

    mutated = %{law | ensures: :"sort_contract_holds:mutated_ensures"}
    mutated_reports = Lynx.verify(beam, [mutated],
      backend: :shen,
      cache: false,
      cutoffs: [{Enum, :sort, 2}],
      debug_dir: Path.join(context.tmp_dir, "sort-contract-mutated")
    )

    assert Enum.any?(mutated_reports, fn report ->
      Enum.any?(report.diagnostics, &String.contains?(&1.message, "certificate does not prove"))
    end)
  end
end
