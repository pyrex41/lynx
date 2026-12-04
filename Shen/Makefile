PYTHON ?= python3
elixir_bin := $(if $(LYNX_SHEN_ELIXIR),$(dir $(LYNX_SHEN_ELIXIR)),$(CURDIR)/.tools/elixir/bin)
otp_bin := $(if $(ERLANG_SHEN_ESCRIPT),$(dir $(ERLANG_SHEN_ESCRIPT)),$(CURDIR)/.tools/otp/bin)
export PATH := $(elixir_bin):$(otp_bin):$(PATH)
export ERL_FLAGS ?= +S 2:2
export LYNX_BACKEND := shen

.PHONY: bootstrap check-tools compile verify native test test-native

frontend_tests := $(sort $(wildcard ../test/lynx/shen*_test.exs) ../test/lynx/sum_append_frontend_test.exs)
frontend_tests := $(patsubst ../%,%,$(frontend_tests))

bootstrap:
	$(PYTHON) scripts/bootstrap.py

check-tools:
	$(PYTHON) scripts/bootstrap.py --check

compile:
	cd .. && MIX_ENV=test mix compile

verify:
	bin/lynx-shen fixture ../test/fixtures/translations/sum.json --proofs proofs/sum.sexp --out build/fixture-host
	bin/lynx-shen fixture ../test/fixtures/translations/higher_order.json --proofs proofs/higher_order.sexp --out build/higher-order-host
	bin/lynx-shen fixture evaluation/shen/sum-append/shen-request.json --out build/sum-append-host

native:
	bin/lynx-shen build-checker
	bin/lynx-shen fixture ../test/fixtures/translations/sum.json --proofs proofs/sum.sexp --checker build/checker/lynx-shen-checker --out build/fixture-native
	bin/lynx-shen fixture ../test/fixtures/translations/higher_order.json --proofs proofs/higher_order.sexp --checker build/checker/lynx-shen-checker --out build/higher-order-native
	bin/lynx-shen fixture evaluation/shen/sum-append/shen-request.json --checker build/checker/lynx-shen-checker --out build/sum-append-native

test: check-tools compile
	cd .. && MIX_ENV=test mix test test/lynx/core_to_leanj_test.exs test/lynx/translation_test.exs $(frontend_tests) --exclude cache --seed 0
	cd .. && MIX_ENV=test mix run --no-compile examples/sum.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/reverse.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/elixir/string.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/elixir/integer.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/elixir/float.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/otp/queue.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/otp/calendar.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/elixir/integer.exs
	cd .. && MIX_ENV=test mix run --no-compile Shen/scripts/verify_original_zip_unzip.exs
	cd .. && MIX_ENV=test mix run --no-compile Shen/scripts/verify_original_unzip_zip.exs
	cd .. && available=$$(elixir -e 'IO.write(function_exported?(Code.ensure_loaded!(:rand), :shuffle_s, 2))') && if [ "$$available" = true ]; then \
		MIX_ENV=test mix run --no-compile Shen/scripts/verify_shuffle_probe.exs Shen/proofs/shuffle_short_probe.shen tmp/shen-short-shuffle && \
		MIX_ENV=test mix run --no-compile Shen/scripts/verify_shuffle_probe.exs Shen/proofs/shuffle_short_probe.shen tmp/shen-short-shuffle-mutated --mutate-expectation; fi
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/ackermann.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/addition.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/even_odd.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/fibonacci.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/gcd.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/hanoi.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/mccarthy91.exs
	cd .. && MIX_ENV=test mix run --no-compile examples/svbench/recursive/mult_commutative.exs
	cd .. && $(PYTHON) -m unittest discover -s Shen/tests -v

test-native: check-tools compile native
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix test $(frontend_tests) --seed 0
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/sum.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/reverse.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/elixir/string.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/elixir/integer.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/elixir/float.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/otp/queue.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/otp/calendar.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/elixir/integer.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile Shen/scripts/verify_original_zip_unzip.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile Shen/scripts/verify_original_unzip_zip.exs
	cd .. && available=$$(elixir -e 'IO.write(function_exported?(Code.ensure_loaded!(:rand), :shuffle_s, 2))') && if [ "$$available" = true ]; then \
		export LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test; \
		mix run --no-compile Shen/scripts/verify_shuffle_probe.exs Shen/proofs/shuffle_short_probe.shen tmp/shen-short-shuffle-native && \
		mix run --no-compile Shen/scripts/verify_shuffle_probe.exs Shen/proofs/shuffle_short_probe.shen tmp/shen-short-shuffle-native-mutated --mutate-expectation; fi
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/ackermann.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/addition.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/even_odd.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/fibonacci.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/gcd.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/hanoi.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/mccarthy91.exs
	cd .. && LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" MIX_ENV=test mix run --no-compile examples/svbench/recursive/mult_commutative.exs
	cd .. && PYTHONPATH=Shen/tests LYNX_SHEN_CHECKER="$(CURDIR)/build/checker/lynx-shen-checker" \
		$(PYTHON) -m unittest -v test_kernel test_runner test_reaches_rule \
			test_tuple_field_induction test_paired_induction test_spawn_certificate
