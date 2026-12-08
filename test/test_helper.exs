# The Rosette tests need Racket and Rosette: run them with `mix test --include rosette`.
ExUnit.start(exclude: [:rosette])
