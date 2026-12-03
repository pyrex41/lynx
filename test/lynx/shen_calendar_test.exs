defmodule Lynx.ShenCalendarTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "calendar adapter and symbolic remainder rewrites have checked certificates", context do
    {module, beam} = compile_calendar_probe(false)
    # These native checks are sanity checks only; the certificate below calls
    # the translated OTP calendar module through the generated BEAM adapter.
    assert :calendar.is_leap_year(2024)
    refute :calendar.is_leap_year(2023)
    assert :calendar.is_leap_year(2400) == :calendar.is_leap_year(2000)
    assert :calendar.is_leap_year(0) != :calendar.is_leap_year(399)
    assert rem(-1 + 400, 400) == 399
    assert rem(-1, 400) == -1

    reports =
      verify(beam, Path.join(context.tmp_dir, "calendar-leap-year"))

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)

    :code.purge(module)
    :code.delete(module)
    assert_mutation_rejected(:otp, "calendar_leap_year_400", context.tmp_dir)
    assert_mutation_rejected(:crossing, "calendar_crossing_zero", context.tmp_dir)
    assert_mutation_rejected(:integer, "integer_add_zero", context.tmp_dir)
    assert_mutation_rejected(:remainder, "calendar_cycle_remainder", context.tmp_dir)
    assert_mutation_rejected(:unguarded_remainder, "calendar_cycle_remainder", context.tmp_dir)
    assert_mutation_rejected(:leap_cycle_399, "calendar_is_leap_year_cycle", context.tmp_dir)

    assert_mutation_rejected(
      :date_cycle_399,
      "calendar_date_to_gregorian_days_cycle",
      context.tmp_dir
    )

    assert_mutation_rejected(
      :quotient_product,
      "calendar_quotient_product_shift",
      context.tmp_dir
    )

    assert_mutation_rejected(
      :quotient_crosses_zero,
      "calendar_quotient_product_shift",
      context.tmp_dir
    )
  end

  defp verify(beam, debug_dir) do
    variable = Lynx.var(:year)

    remainder_400_cases =
      "(cases-remainder-bound \"year\" \"400\" (normalize) (normalize))"

    remainder_100_cases =
      "(cases-remainder-bound \"year\" \"100\" #{remainder_400_cases} #{remainder_400_cases})"

    remainder_cases =
      "(cases-remainder-bound \"year\" \"4\" #{remainder_100_cases} #{remainder_100_cases})"

    laws = [
      %{
        name: {:calendar_quotient_product_shift, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_quotient_product_shift,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_div_shift, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_div_shift,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_era_remainder_cycle, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_era_remainder_cycle,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_div_rem_identity, [variable]},
        requires: :calendar_div_rem_identity_requires,
        ensures: :calendar_div_rem_identity,
        proof: "(cases-integer \"year\" (normalize) (vacuous))"
      },
      %{
        name: {:calendar_div_rem_shifted, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_div_rem_shifted,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_div_rem_base, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_div_rem_base,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_year_of_era_cycle, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_year_of_era_cycle,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_era_days_cycle, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_era_days_cycle,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_days_of_era_cycle, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_days_of_era_cycle,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_january_formula_cycle, [variable]},
        requires: :calendar_div_shift_requires,
        ensures: :calendar_january_formula_cycle,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"1\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_date_to_gregorian_days_cycle, [variable]},
        requires: :calendar_year_nonnegative_requires,
        ensures: :calendar_date_to_gregorian_days_cycle,
        proof:
          "(cases-integer \"year\" (cases-integer-bound \"year\" \"0\" (vacuous) (cases-integer-bound \"year\" \"1\" (normalize) (normalize))) (vacuous))"
      },
      %{
        name: {:calendar_date_cycle_year_zero, []},
        ensures: :calendar_date_cycle_year_zero,
        proof: "(normalize)"
      },
      %{
        name: {:calendar_leap_year_400, []},
        ensures: :calendar_leap_year_400,
        proof: "(normalize)"
      },
      %{
        name: {:integer_add_zero, [variable]},
        requires: :integer_add_zero_requires,
        ensures: :integer_add_zero,
        proof: "(cases-integer \"year\" (normalize) (vacuous))"
      },
      %{
        name: {:calendar_cycle_remainder, [variable]},
        requires: :calendar_cycle_remainder_requires,
        ensures: :calendar_cycle_remainder,
        proof:
          "(cases-integer \"year\" (cases-integer-sign \"year\" (vacuous) (normalize)) (vacuous))"
      },
      %{
        name: {:calendar_crossing_zero, []},
        ensures: :calendar_crossing_zero,
        proof: "(normalize)"
      },
      %{
        name: {:calendar_remainder_split, [variable]},
        requires: :calendar_cycle_remainder_requires,
        ensures: :calendar_remainder_split,
        proof:
          "(cases-integer \"year\" (cases-integer-sign \"year\" (vacuous) (cases-remainder-bound \"year\" \"4\" (normalize) (normalize))) (vacuous))"
      },
      %{
        name: {:calendar_is_leap_year_cycle, [variable]},
        requires: :calendar_is_leap_year_cycle_requires,
        ensures: :calendar_is_leap_year_cycle,
        proof:
          "(cases-integer \"year\" (cases-integer-sign \"year\" (vacuous) #{remainder_cases}) (vacuous))"
      }
    ]

    Lynx.verify(beam, laws, backend: :shen, cache: false, debug_dir: debug_dir)
  end

  defp compile_calendar_probe(false), do: compile_calendar_probe_source(false)
  defp compile_calendar_probe(mutation), do: compile_calendar_probe_source(mutation)

  defp assert_mutation_rejected(mutation, law_name, tmp_dir) do
    {module, beam} = compile_calendar_probe(mutation)
    reports = verify(beam, Path.join(tmp_dir, "calendar-#{mutation}-mutated"))

    failures =
      for report <- reports,
          diagnostic <- report.diagnostics,
          diagnostic.severity == :error,
          String.contains?(diagnostic.message, "certificate does not prove"),
          do: diagnostic.message

    assert Enum.any?(failures, &String.contains?(&1, law_name)),
           "expected #{law_name} mutation to be rejected: #{inspect(reports, pretty: true)}"

    :code.purge(module)
    :code.delete(module)
  end

  defp compile_calendar_probe_source(mutation) do
    integer_identity =
      if mutation == :integer, do: "year + 1 === year", else: "year + 0 === year"

    leap_year_expectation = if mutation == :otp, do: "false", else: "true"

    crossing_expression =
      if mutation == :crossing,
        do: "rem(-1 + 400, 400) === rem(-1, 400)",
        else: "rem(-1 + 400, 400) !== rem(-1, 400)"

    remainder_guard =
      if mutation == :unguarded_remainder,
        do: "is_integer(year)",
        else: "is_integer(year) and year >= 0"

    remainder_offset = if mutation == :remainder, do: 401, else: 400
    leap_cycle_offset = if mutation == :leap_cycle_399, do: 399, else: 400
    date_cycle_offset = if mutation == :date_cycle_399, do: 399, else: 400
    quotient_product_offset = if mutation == :quotient_product, do: 400, else: 800

    quotient_product_expression =
      if mutation == :quotient_crosses_zero do
        "(div(year + 4, 4) - 2) * 4 === div(year - 4, 4) * 4"
      else
        "(div(year + 400, 400) + 1) * 400 === div(year + #{quotient_product_offset}, 400) * 400"
      end

    source = """
    defmodule Lynx.Shen.CalendarProbe do
      @compile :debug_info

      def calendar_leap_year_400 do
        :calendar.is_leap_year(400) === #{leap_year_expectation}
      end

      def integer_add_zero_requires(year) do
        is_integer(year)
      end

      def integer_add_zero(year) do
        #{integer_identity}
      end

      def calendar_cycle_remainder_requires(year) do
        #{remainder_guard}
      end

      def calendar_cycle_remainder(year) do
        # The moduli mirror the year residues used by OTP's leap-year code.
        rem(year + #{remainder_offset}, 4) === rem(year, 4) and
          rem(year + #{remainder_offset}, 16) === rem(year, 16) and
          rem(year + #{remainder_offset}, 100) === rem(year, 100) and
          rem(year + #{remainder_offset}, 400) === rem(year, 400)
      end

      def calendar_crossing_zero do
        #{crossing_expression}
      end

      def calendar_remainder_split(year) do
        rem(year, 4) === 0 or rem(year, 4) !== 0
      end

      def calendar_is_leap_year_cycle_requires(year) do
        is_integer(year) and year >= 0
      end

      def calendar_is_leap_year_cycle(year) do
        :calendar.is_leap_year(year + #{leap_cycle_offset}) ===
          :calendar.is_leap_year(year)
      end

      def calendar_div_shift_requires(year) do
        is_integer(year) and year >= 1
      end

      def calendar_year_nonnegative_requires(year) do
        is_integer(year) and year >= 0
      end

      def calendar_div_shift(year) do
        div(year + 399, 400) === div(year - 1, 400) + 1
      end

      def calendar_quotient_product_shift(year) do
        #{quotient_product_expression}
      end

      def calendar_era_remainder_cycle(year) do
        rem(year + 399, 400) === rem(year - 1, 400)
      end

      def calendar_div_rem_identity(year) do
        year - div(year, 400) * 400 === rem(year, 400)
      end

      def calendar_div_rem_shifted(year) do
        shifted = year + 399
        shifted - div(shifted, 400) * 400 === rem(shifted, 400)
      end

      def calendar_div_rem_base(year) do
        base = year - 1
        base - div(base, 400) * 400 === rem(base, 400)
      end

      def calendar_year_of_era_cycle(year) do
        shifted = year + 399
        base = year - 1
        shifted - div(shifted, 400) * 400 ===
          base - div(base, 400) * 400
      end

      def calendar_january_formula_cycle(year) do
        shifted = year + 399
        base = year - 1
        shifted_era = div(shifted, 400)
        base_era = div(base, 400)
        shifted_year_of_era = shifted - shifted_era * 400
        base_year_of_era = base - base_era * 400

        shifted_days_of_era =
          365 * shifted_year_of_era + div(shifted_year_of_era, 4) -
            div(shifted_year_of_era, 100) + 306

        base_days_of_era =
          365 * base_year_of_era + div(base_year_of_era, 4) -
            div(base_year_of_era, 100) + 306

        shifted_era * 146_097 + shifted_days_of_era - 60 ===
          base_era * 146_097 + 146_097 + base_days_of_era - 60
      end

      def calendar_era_days_cycle(year) do
        shifted = year + 399
        base = year - 1
        div(shifted, 400) * 146_097 === div(base, 400) * 146_097 + 146_097
      end

      def calendar_days_of_era_cycle(year) do
        shifted = year + 399
        base = year - 1
        shifted_year_of_era = shifted - div(shifted, 400) * 400
        base_year_of_era = base - div(base, 400) * 400
        shifted_days_of_era =
          365 * shifted_year_of_era + div(shifted_year_of_era, 4) -
            div(shifted_year_of_era, 100) + 306
        base_days_of_era =
          365 * base_year_of_era + div(base_year_of_era, 4) -
            div(base_year_of_era, 100) + 306
        shifted_days_of_era === base_days_of_era
      end

      def calendar_div_rem_identity_requires(year) do
        is_integer(year) and year >= 0
      end

      def calendar_date_to_gregorian_days_cycle(year) do
        :calendar.date_to_gregorian_days({year + #{date_cycle_offset}, 1, 1}) ===
          :calendar.date_to_gregorian_days({year, 1, 1}) + 146_097
      end

      def calendar_date_cycle_year_zero do
        :calendar.date_to_gregorian_days({400, 1, 1}) ===
          :calendar.date_to_gregorian_days({0, 1, 1}) + 146_097
      end

    end
    """

    [{module, beam}] = Code.compile_string(source)
    {module, beam}
  end
end
