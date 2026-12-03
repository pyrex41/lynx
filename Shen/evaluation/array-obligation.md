# OTP array update: certificate obligation

The target is the unchanged `set_obeys_update_contract` law in
`examples/otp/array.exs`, over **all terms** for which the first `array:set/3`
returns. Testing arrays created by `array:new` is useful regression coverage,
but is not a proof of that law: its precondition does not require a canonical
array or bound the tree depth.

A useful intermediate judgment mirrors the existing Lean proof. For every
successful `set(Index, First, Array)`, derive a nonnegative integer index `i`,
an original integer size `n`, a cached tuple `cache`, a valid position `p`,
and fields `z`, `fixed`, `default`, `ci`, `tree`, `bits` such that:

* `size(Array)` returns `n`, `ci <= i + z < ci + 16`, and `p` is the
  corresponding one-based tuple position.
* For **every** replacement value `v`, `set(Index, v, Array)` returns the
  same prepared array except that position `p` contains `v`, and its size is
  `max(n, i + 1)`.

The key is that preparation of the tree and cached leaf does not depend on
the replacement value. Once established, readback and a second write take the
cache-hit path, giving readback, size, and exact last-write-wins. The proof
must cover cache hits, cache misses, in-capacity growth, tree growth, fixed
arrays (whose out-of-range update fails), arbitrary defaults, and successful
operations on noncanonical inputs. The recursive growth and bit-finding
operations require a sound rule for successful results of partial recursive
computations; finite evaluation alone cannot establish this judgment.

The missing obligation is a checked derivation of this prepared-array judgment
from the **translated installed OTP definitions**, plus a checked connection
from it to the original requires/ensures theorem. An AST recognition shortcut,
a finite collection of closed examples, or assuming this judgment as a
certificate primitive would not establish the original law. The existing
`shen_array_parity_test.exs` explicitly checks that normalization alone rejects
the symbolic contract.

`test/lynx/shen_array_otp_regression_test.exs` exercises fixed, sparse, default,
growth, overwrite, and boundary cases against the real installed OTP module;
its false readback mutation is rejected. These tests are evidence about those
instances only. `shen_array_parity_test.exs` additionally checks a closed true
and false OTP program through the Shen backend.
