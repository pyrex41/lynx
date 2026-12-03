defmodule Lynx.ShenSortMergeAccumulatorTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "checked comparator split supports OTP merge reasoning and rejects a false branch claim", context do
    [{module, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenSortMergeAccumulator do
        @compile :debug_info
        def comparator_total(left, right), do: is_boolean(left <= right)
        def comparator_always_true(left, right), do: left <= right

        def multiplicity([], _value), do: 0
        def multiplicity([head | tail], value),
          do: if(head === value, do: 1, else: 0) + multiplicity(tail, value)
      end
      """)

    params = [Lynx.var(:left), Lynx.var(:right)]
    proof = ~s|(returns (cases-erlang-order "left" "right" (evaluate) (evaluate)))|
    opts = [
      backend: :shen,
      cache: false,
      debug_dir: Path.join(context.tmp_dir, "comparator-split")
    ]

    total_law = %{
      name: {:comparator_total, params},
      ensures: :comparator_total,
      proof: proof
    }
    total_reports = Lynx.verify(beam, [total_law], opts)
    assert Enum.all?(total_reports, &(&1.status == :ok)), inspect(total_reports, pretty: true)

    false_law = %{
      name: {:comparator_always_true, params},
      ensures: :comparator_always_true,
      proof: proof
    }
    false_reports =
      Lynx.verify(beam, [false_law],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "comparator-false"))
      )
    assert Enum.any?(false_reports, &(&1.status == :error)), inspect(false_reports, pretty: true)

    assert apply(module, :comparator_total, [2, 5])
    refute apply(module, :comparator_always_true, [5, 2])

    left = [1, 3, 3, 8]
    right = [2, 3, 7]
    acc = [3, 9]
    actual = :lists.merge(left, right) ++ acc
    expected = left ++ right ++ acc
    assert apply(module, :multiplicity, [actual, 3]) ==
             apply(module, :multiplicity, [expected, 3])
    refute apply(module, :multiplicity, [actual, 3]) ==
             apply(module, :multiplicity, [expected, 3]) + 1
  end
end
