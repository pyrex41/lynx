defmodule Lynx.RosetteTest do
  use ExUnit.Case, async: true

  # These need Racket and Rosette, so `mix test` excludes them by default.
  @moduletag :rosette

  @fixtures Path.expand("../fixtures/translations", __DIR__)

  defp var(name), do: %{"kind" => "var", "name" => name}
  defp integer(value), do: %{"kind" => "integer", "value" => value}

  defp call(name, args) do
    %{
      "kind" => "remote_call",
      "module" => "Erlang.erlang",
      "name" => name,
      "args" => args,
      "purity" => "pure"
    }
  end

  defp bind(name, computation, body) do
    %{"kind" => "bind", "vars" => [var(name)], "computation" => computation, "body" => body}
  end

  # A law over one integer `x`, bound to variable 0, that ensures `body`.
  defp law(name, body) do
    helper = fn suffix, body ->
      %{
        "kind" => "def",
        "name" => "#{name}_#{suffix}",
        "params" => [var(0)],
        "purity" => "pure",
        "body" => body
      }
    end

    [
      %{
        "module" => "Erlang.sample",
        "contents" => [
          helper.("requires", call("is_integer", [var(0)])),
          helper.("ensures", body)
        ]
      },
      %{
        "module" => "Erlang.sample._laws",
        "contents" => [
          %{
            "kind" => "theorem",
            "name" => name,
            "params" => ["x"],
            "requires" => %{"name" => "#{name}_requires", "purity" => "pure"},
            "ensures" => %{"name" => "#{name}_ensures", "purity" => "pure"}
          }
        ]
      }
    ]
  end

  test "finds no counterexample of the laws Lean proves" do
    for path <- Path.wildcard(Path.join(@fixtures, "*.json")) do
      files = path |> File.read!() |> JSON.decode!() |> Map.fetch!("files")
      failures = for {:fail, description} <- Lynx.Rosette.check(files), do: description
      assert failures == [], "false counterexample in #{Path.basename(path)}"
    end
  end

  test "checks every law of sum.json within its bounds" do
    files = @fixtures |> Path.join("sum.json") |> File.read!() |> JSON.decode!()
    report = Lynx.Rosette.check(files["files"])
    assert Enum.map(report, &elem(&1, 0)) == [:pass_unbounded, :pass_unbounded, :pass_unbounded]
  end

  test "finds a counterexample of a false law" do
    # x + 1 =:= x
    sum = call("+", [var(0), integer(1)])
    files = law("successor", bind(1, sum, call("=:=", [var(1), var(0)])))

    assert [{:fail, description}] = Lynx.Rosette.check(files)
    assert description =~ "Erlang.sample._laws.successor: x = "

    assert_raise RuntimeError, ~r/Rosette found a counterexample/, fn ->
      Lynx.Rosette.falsify!(files)
    end
  end

  test "finds the one integer that breaks a law" do
    # x =/= 123456
    files = law("needle", call("=/=", [var(0), integer(123_456)]))

    assert [{:fail, description}] = Lynx.Rosette.check(files)
    assert description =~ "x = 123456"
  end

  test "leaves what it does not model to Lean" do
    files = law("node", call("node", []))

    assert [{status, description}] = Lynx.Rosette.check(files)
    assert status in [:partial, :skip]
    assert description =~ "not modelled"
  end

  test "models sequential process dictionary and self/0" do
    # put(:k, x), get(:k) =:= x -> PASS
    put_call = %{
      call("put", [%{"kind" => "atom", "value" => "k"}, var(0)])
      | "purity" => "sequential"
    }

    get_call = %{call("get", [%{"kind" => "atom", "value" => "k"}]) | "purity" => "sequential"}
    eq_call = call("=:=", [var(2), var(0)])
    body = bind(1, put_call, bind(2, get_call, eq_call))

    files =
      law("proc_dict_ok", body)
      |> update_in([Access.at(0), "contents", Access.at(1), "purity"], fn _ -> "sequential" end)
      |> update_in([Access.at(1), "contents", Access.at(0), "ensures", "purity"], fn _ ->
        "sequential"
      end)

    assert [{:pass_unbounded, _}] = Lynx.Rosette.check(files)

    # put(:k, x), get(:k) =/= 99 -> FAIL with x = 99
    neq_call = call("=/=", [var(2), integer(99)])
    bad_body = bind(1, put_call, bind(2, get_call, neq_call))

    bad_files =
      law("proc_dict_bad", bad_body)
      |> update_in([Access.at(0), "contents", Access.at(1), "purity"], fn _ -> "sequential" end)
      |> update_in([Access.at(1), "contents", Access.at(0), "ensures", "purity"], fn _ ->
        "sequential"
      end)

    assert [{:fail, description}] = Lynx.Rosette.check(bad_files)
    assert description =~ "x = 99"
  end

  test "finds a symbolic byte counterexample in binaries" do
    # requires: is_binary(b), ensures: b =/= <<42>>
    files = [
      %{
        "module" => "Erlang.bin_sample",
        "contents" => [
          %{
            "kind" => "def",
            "name" => "bin_needle_requires",
            "params" => [var(0)],
            "purity" => "pure",
            "body" => call("is_binary", [var(0)])
          },
          %{
            "kind" => "def",
            "name" => "bin_needle_ensures",
            "params" => [var(0)],
            "purity" => "pure",
            "body" =>
              call("=/=", [var(0), %{"kind" => "bitstring", "bytes" => [42], "last_bits" => 0}])
          }
        ]
      },
      %{
        "module" => "Erlang.bin_sample._laws",
        "contents" => [
          %{
            "kind" => "theorem",
            "name" => "bin_needle",
            "params" => ["b"],
            "requires" => %{"name" => "bin_needle_requires", "purity" => "pure"},
            "ensures" => %{"name" => "bin_needle_ensures", "purity" => "pure"}
          }
        ]
      }
    ]

    assert [{:fail, description}] = Lynx.Rosette.check(files)
    assert description =~ "b = <<42>>"
  end

  test "leaves concurrent laws to Lean" do
    files = [
      %{
        "module" => "Erlang.conc_sample",
        "contents" => [
          %{
            "kind" => "def",
            "name" => "conc_ensures",
            "params" => [],
            "purity" => "concurrent",
            "body" => %{"kind" => "return", "values" => [%{"kind" => "atom", "value" => "true"}]}
          }
        ]
      },
      %{
        "module" => "Erlang.conc_sample._laws",
        "contents" => [
          %{
            "kind" => "theorem",
            "name" => "conc",
            "params" => [],
            "ensures" => %{"name" => "conc_ensures", "purity" => "concurrent"}
          }
        ]
      }
    ]

    assert [{:skip, description}] = Lynx.Rosette.check(files)
    assert description =~ "left to Lean"
  end

  test "supports configurable bounds options" do
    files = @fixtures |> Path.join("sum.json") |> File.read!() |> JSON.decode!()

    report =
      Lynx.Rosette.check(files["files"], max_combos: 50, max_steps: 50_000, max_path_calls: 200)

    assert Enum.map(report, &elem(&1, 0)) == [:pass_unbounded, :pass_unbounded, :pass_unbounded]
  end

  test "reports unbounded integer/boolean pass without claiming a kernel proof" do
    # requires: is_integer(x), ensures: x + 0 =:= x
    sum = call("+", [var(0), integer(0)])
    files = law("add_zero", bind(1, sum, call("=:=", [var(1), var(0)])))

    assert [{:pass_unbounded, description}] = Lynx.Rosette.check(files)
    assert description =~ "no counterexample over all integers/booleans"
  end

  test "reports VACUOUS when requires is unsatisfiable" do
    # requires: is_integer(x) and x > 5 and x < 3
    gt5 = call(">", [var(0), integer(5)])
    lt3 = call("<", [var(0), integer(3)])
    is_int = call("is_integer", [var(0)])

    req_body =
      bind(
        1,
        is_int,
        bind(
          2,
          gt5,
          bind(3, lt3, bind(4, call("and", [var(2), var(3)]), call("and", [var(1), var(4)])))
        )
      )

    files =
      law("vacuous_law", call("=:=", [var(0), var(0)]))
      |> put_in([Access.at(0), "contents", Access.at(0), "body"], req_body)

    assert [{:vacuous, description}] = Lynx.Rosette.check(files)
    assert description =~ "unsatisfiable"
  end

  test "does not misread negated is_integer requires as integer-only" do
    # requires: not is_integer(x), ensures: x =/= :ok
    not_int = bind(1, call("is_integer", [var(0)]), call("not", [var(1)]))

    files =
      law("not_int_law", call("=/=", [var(0), %{"kind" => "atom", "value" => "ok"}]))
      |> put_in([Access.at(0), "contents", Access.at(0), "body"], not_int)

    assert [{:fail, description}] = Lynx.Rosette.check(files)
    assert description =~ "x = :ok"
  end

  test "models bitwise band mask and negative bsr accurately" do
    # requires: is_integer(x), ensures: band(x, 255) >= 0
    masked = call("band", [var(0), integer(255)])
    files = law("band_nonneg", bind(1, masked, call(">=", [var(1), integer(0)])))
    assert [{:pass_unbounded, _}] = Lynx.Rosette.check(files)

    # requires: is_integer(x), ensures: bsr(x, 1) =/= -2 -> FAIL with x = -3 or -4
    shifted = call("bsr", [var(0), integer(1)])
    neg_files = law("bsr_neg", bind(1, shifted, call("=/=", [var(1), integer(-2)])))
    assert [{:fail, description}] = Lynx.Rosette.check(neg_files)
    assert description =~ ~r/x = -(3|4)/
  end

  test "preserves path constraint when matching symbolic binary against literal pattern" do
    # requires: is_binary(b), ensures: case b of <<65>> -> b == <<65>>; _ -> true end
    match_expr = %{
      "kind" => "match",
      "expressions" => [var(0)],
      "cases" => [
        %{
          "patterns" => [%{"kind" => "bitstring", "bytes" => [65], "last_bits" => 0}],
          "body" =>
            call("=:=", [var(0), %{"kind" => "bitstring", "bytes" => [65], "last_bits" => 0}])
        },
        %{
          "patterns" => [%{"kind" => "wildcard"}],
          "body" => %{"kind" => "return", "values" => [%{"kind" => "atom", "value" => "true"}]}
        }
      ]
    }

    files = [
      %{
        "module" => "Erlang.bin_pat",
        "contents" => [
          %{
            "kind" => "def",
            "name" => "pat_requires",
            "params" => [var(0)],
            "purity" => "pure",
            "body" => call("is_binary", [var(0)])
          },
          %{
            "kind" => "def",
            "name" => "pat_ensures",
            "params" => [var(0)],
            "purity" => "pure",
            "body" => match_expr
          }
        ]
      },
      %{
        "module" => "Erlang.bin_pat._laws",
        "contents" => [
          %{
            "kind" => "theorem",
            "name" => "pat",
            "params" => ["b"],
            "requires" => %{"name" => "pat_requires", "purity" => "pure"},
            "ensures" => %{"name" => "pat_ensures", "purity" => "pure"}
          }
        ]
      }
    ]

    assert [{:pass, _}] = Lynx.Rosette.check(files)
  end

  test "models bitstring_constructor roundtrip" do
    # requires: is_integer(x), ensures: byte_size(<<x::8>>) =:= 1
    ctor = %{
      "kind" => "bitstring_constructor",
      "segments" => [
        %{
          "type" => "integer",
          "size" => integer(8),
          "unit" => 1,
          "signed" => false,
          "endian" => "big",
          "value" => var(0)
        }
      ]
    }

    files =
      law(
        "byte_ctor",
        bind(1, ctor, bind(2, call("byte_size", [var(1)]), call("=:=", [var(2), integer(1)])))
      )

    assert [{:pass_unbounded, _}] = Lynx.Rosette.check(files)
  end
end
