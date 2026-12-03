defmodule Lynx.ShenZipParityTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "closed zip and unzip scenarios agree with host OTP", context do
    {module, beam} =
      compile_erlang!(
        """
        -module(shen_zip_parity_probe).
        -export([zip_equal/0, zip_unequal_left_longer/0, zip_unequal_right_longer/0,
                 zip_improper_left/0,
                 zip_improper_right/0, unzip_roundtrip/0]).

        zip_equal() ->
            lists:zip([a, b], [1, 2]) =:= [{a, 1}, {b, 2}].

        zip_unequal_left_longer() ->
            try lists:zip([a, b, c], [1]) of
                _ -> false
            catch
                error:function_clause -> true
            end.

        zip_unequal_right_longer() ->
            try lists:zip([a], [1, 2, 3]) of
                _ -> false
            catch
                error:function_clause -> true
            end.

        zip_improper_left() ->
            try lists:zip([a | tail], [1, 2]) of
                _ -> false
            catch
                error:function_clause -> true
            end.

        zip_improper_right() ->
            try lists:zip([a, b], [1 | tail]) of
                _ -> false
            catch
                error:function_clause -> true
            end.

        unzip_roundtrip() ->
            lists:unzip(lists:zip([a, b], [1, 2])) =:= {[a, b], [1, 2]}.
        """,
        context.tmp_dir
      )

    assert {:module, ^module} =
             :code.load_binary(module, ~c"shen_zip_parity_probe.erl", beam)

    scenarios = [
      zip_equal: true,
      zip_unequal_left_longer: true,
      zip_unequal_right_longer: true,
      zip_improper_left: true,
      zip_improper_right: true,
      unzip_roundtrip: true
    ]

    for {name, expected} <- scenarios do
      assert apply(module, name, []) == expected, "host OTP disagreed for #{name}"

      law = %{name: {name, []}, ensures: name, proof: "(returns (evaluate))"}

      reports =
        Lynx.verify(beam, [law],
          backend: :shen,
          cache: false,
          debug_dir: Path.join(context.tmp_dir, Atom.to_string(name))
        )

      assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
             "#{name}: #{inspect(reports, pretty: true)}"
    end
  end

  defp compile_erlang!(source, directory) do
    path = Path.join(directory, "shen_zip_parity_probe.erl")
    File.write!(path, source)

    case :compile.file(String.to_charlist(path), [
           :binary,
           :debug_info,
           :return_errors,
           :return_warnings
         ]) do
      {:ok, module, beam, _warnings} -> {module, beam}
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile zip parity fixture: #{inspect(other)}")
    end
  end
end
