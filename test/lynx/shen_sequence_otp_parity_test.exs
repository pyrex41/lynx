defmodule Lynx.ShenSequenceOtpParityTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "translated OTP sequence cases agree with native OTP on concrete boundaries", context do
    {module, beam} = compile_sequence_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"sequence_probe", beam)

    # These are concrete observations only. They intentionally make no claim
    # about a symbolic sequence-loop invariant.
    cases = [
      {:ascending, [], true},
      {:descending, [], true},
      {:ascending_empty, [], true},
      {:descending_empty, [], true},
      {:zero_step, [], true},
      {:wrong_direction, [], true},
      {:non_integer_step, [], true}
    ]

    for {name, args, expected} <- cases do
      native = apply(module, name, args)
      assert native == expected, "native OTP #{name}: #{inspect(native)}"

      law = %{name: {name, []}, ensures: name, proof: "(returns (evaluate))"}

      reports =
        Lynx.verify(beam, [law],
          backend: :shen,
          cache: false,
          debug_dir: Path.join(context.tmp_dir, Atom.to_string(name))
        )

      assert Enum.all?(reports, &(&1.status == :ok)), "#{name}: #{inspect(reports, pretty: true)}"
    end
  end

  defp compile_sequence_probe(directory) do
    path = Path.join(directory, "shen_sequence_otp_parity_probe.erl")

    File.write!(
      path,
      """
      -module(shen_sequence_otp_parity_probe).
      -export([ascending/0, descending/0, ascending_empty/0, descending_empty/0,
               zero_step/0, wrong_direction/0, non_integer_step/0]).
      ascending() -> lists:seq(1, 4, 1) =:= [1, 2, 3, 4].
      descending() -> lists:seq(4, 1, -1) =:= [4, 3, 2, 1].
      ascending_empty() -> lists:seq(1, 0) =:= [].
      descending_empty() -> lists:seq(0, -1) =:= [].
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
