# Run on OTP 29: elixir Shen/tests/otp_self_exit.exs
# These are concrete observations, not an exhaustive scheduler proof.
defmodule OtpSelfExit do
  def run(fun) do
    parent = self()
    token = make_ref()
    {pid, ref} = spawn_monitor(fn -> fun.(parent, token) end)
    collect(pid, ref, token, [])
  end

  defp collect(pid, ref, token, messages) do
    receive do
      {^token, message} ->
        collect(pid, ref, token, [message | messages])

      {:DOWN, ^ref, :process, ^pid, reason} ->
        {Enum.reverse(messages), reason}
    after
      5_000 -> raise "OTP worker timed out"
    end
  end
end

# Send an older signal from the same sender before the synchronous request.
# The continuation must not send its marker, even with an earlier message.
{[], :alma} =
  OtpSelfExit.run(fn parent, token ->
    send(self(), :older)
    :erlang.exit(self(), :alma)
    send(parent, {token, :continued})
  end)

# With asynchronous self-signalling and exit trapping, both signals become
# mailbox messages in sender order, and the call returns to its continuation.
{[{:observed, :older, {:EXIT, :self, :alma}}, :continued], :normal} =
  OtpSelfExit.run(fn parent, token ->
    Process.flag(:trap_exit, true)
    me = self()
    send(me, :older)
    true = :erlang.exit_signal(me, :alma)
    first = receive do message -> message end
    second = receive do message -> message end
    second = case second do
      {:EXIT, ^me, reason} -> {:EXIT, :self, reason}
      other -> other
    end
    send(parent, {token, {:observed, first, second}})
    send(parent, {token, :continued})
  end)

IO.puts("OTP self-exit and asynchronous older-message controls passed")
