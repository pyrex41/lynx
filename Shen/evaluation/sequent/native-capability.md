# Shen/JIT native slice capability probe

At revision `73c0d88`, using the toolchain pinned by `Shen/toolchains.json`
(Shen/JIT 0.13, kernel 43.7, Yggdrasil `32bb2163907592221bf98b0b17e6959ef45183a8`),
the following scratch program was loaded on the host and independently shaken
and built into a native image:

```shen
(datatype cap.rule ____ cap.token : cap.type;)
(defcc <cap-sum>
  N + <cap-sum> := (+ N <cap-sum>) where (number? N);
  N := N where (number? N);)
(define cap.main
  -> (do
       (output "grammar=~A~%"
               (compile (/. X (<cap-sum> X)) [1 + 2 + 3]))
       (output "type-good=~A type-bad=~A number=~A~%"
               (shen.typecheck cap.token cap.type)
               (shen.typecheck cap.other cap.type)
               (shen.typecheck 1 number))))
(cap.main)
```

Host output: `grammar=6`, `type-good=cap.type type-bad=false number=number`.
Native output: `grammar=6`, `type-good=false type-bad=false number=number`.
The trusted datatype rule is accepted by the host but is not retained in the
slice: `probe.kl` contains `<cap-sum>` and `cap.main`, but not
`cap.rule#type` or its registration. The ordinary built-in number judgment
still works. This is a false negative, not evidence that datatype rules are
enforced by the native slice.

The entrypoints were Shen/JIT `eval -l probe.shen`, then, from the Yggdrasil
checkout, `shen-jit eval -q -l yggdrasil.shen -e '(yggdrasil.shake
["/absolute/path/probe.shen"] "/absolute/path/slice")'`, followed by
`SHEN_JIT=/path/to/shen-jit bash builders/jit/build.sh slice binary` and the
resulting binary. On the shared Linux container, single unbenchmarked wall
times were approximately 0.012s host, 0.087s shake, 0.238s build, and
0.002s native; the image was 2,308,392 bytes. The builder reported 357 slice,
410 port, 9 support and 2 user definitions.

The manifest says `needs-eval=true` and `reaches=eval`. Consequently this image
would be rejected by the production `Shen/scripts/runner.py` `build_checker`
manifest checks, which require `needs-eval=false` and `cannot-reach=eval`.
The grammar result only establishes that this grammar, expanded before image
construction, parses at runtime; it does not demonstrate runtime `defcc`
definition or dynamic datatype registration. This was a separate minimal image,
not the production checker, and no toolchain or build caches were copied into
the repository.
