defmodule Lynx.ShenSequenceOtpParityTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "translated OTP sequence cases agree with native OTP on concrete boundaries", context do
    {module, beam} = compile_sequence_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"sequence_probe", beam)

    for name <- ~w(ascending descending ascending_empty descending_empty
                   zero_step wrong_direction non_integer_step)a do
      assert apply(module, name, []), "native OTP #{name} did not return true"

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

  @tag :tmp_dir
  test "translated nonunit-step sequence preserves a negative first element", context do
    {module, beam} = compile_sequence_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"sequence_probe", beam)
    assert apply(module, :negative_nonunit_first, [])

    reports =
      Lynx.verify(beam, [
        %{name: {:negative_nonunit_first, []}, ensures: :negative_nonunit_first, proof: "(returns (evaluate))"}
      ],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "negative-nonunit-first")
      )

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)
  end

  defp compile_sequence_probe(directory) do
    path = Path.join(directory, "shen_sequence_otp_parity_probe.erl")

    File.write!(
      path,
      """
      -module(shen_sequence_otp_parity_probe).
      -export([ascending/0, descending/0, ascending_empty/0, descending_empty/0,
               zero_step/0, wrong_direction/0, non_integer_step/0,
               negative_nonunit_first/0]).
      ascending() -> lists:seq(1, 4, 1) =:= [1, 2, 3, 4].
      descending() -> lists:seq(4, 1, -1) =:= [4, 3, 2, 1].
      ascending_empty() -> lists:seq(1, 0) =:= [].
      descending_empty() -> lists:seq(0, -1) =:= [].
      negative_nonunit_first() -> lists:nth(1, lists:seq(-3, 1, 2)) =:= -3.
      zero_step() ->
        try lists:seq(1, 4, 0) of _ -> false
        catch error:badarg -> true end.
      wrong_direction() ->
        try lists:seq(1, 4, -1) of _ -> false
        catch error:badarg -> true end.
      non_integer_step() ->
        try lists:seq(1, 4, nope) of _ -> false
        catch error:badarg -> true end.
      """
    )

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile OTP sequence parity probe: #{inspect(other)}")
    end
  end
end
