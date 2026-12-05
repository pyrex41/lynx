# Run with the installed pinned Elixir and OTP, without loading Lynx.
otp = Path.join([to_string(:code.root_dir()), "releases", to_string(:erlang.system_info(:otp_release)), "OTP_VERSION"])
IO.puts("otp=#{String.trim(File.read!(otp))}")
IO.puts("elixir=#{System.version()}")

for {module, function, args} <- [
      {Integer, :ceil_div, [4, 2]},
      {Integer, :popcount, [4]},
      {:rand, :shuffle_s, [[], :rand.seed_s(:exsplus, {1, 2, 3})]}
    ] do
  {:module, ^module} = Code.ensure_loaded(module)
  exported = function_exported?(module, function, length(args))

  result =
    try do
      apply(module, function, args)
      "returned"
    rescue
      UndefinedFunctionError -> "undefined"
    end

  IO.puts("#{inspect(module)}.#{function}/#{length(args)} exported=#{exported} call=#{result}")
end
