# Fresh final PC/GPR and memory endpoint rebuild

Prerequisites: initialize the pinned firrtl2coq submodule and install the `/home/chensj/.opam` switch `nutshell-proof` used by `scripts/with-proof-env.sh` (Coq8.20.1, OCaml4.14.2 and the imported MathComp libraries). The selected generated NutCore AST and every canonical proof dependency are committed sources; rerunning the Scala/OCaml generator is unnecessary for this proof-source rebuild.

From a clean clone, the shortest build and recursive kernel sequence is:

```sh
git submodule update --init verification/firrtl2coq
sh verification/scripts/build-final-normal-net-endpoints.sh --output-dir verification/build/reproduce-final-normal-net --jobs 4
sh verification/scripts/with-proof-env.sh python3 verification/scripts/prepare-pc-gpr-normal-net-kernel.py --verification-root verification/build/reproduce-final-normal-net/verification --transformation-report verification/build/reproduce-final-normal-net/transformation.json --output-dir verification/build/reproduce-final-normal-net/kernel-review --include-memory --run-kernel
```

Choose a fresh output path. The build entrypoint first executes the idempotent semantics-patch verifier/applicator, then copies **only library `.v` sources**, freezes the actual proof-source closure through coqdep, expands aliases and replays the two exact audited Include qualifications. It builds the needed generic library in coqdep topological order, followed by the proof closure using the existing memory-gated scheduler. It copies no existing library or proof `.vo`, and reads no previous build directory/report as an input. Every coqc uses the home toolchain and the shared75% host-memory gate.

`--prepare-only` on the build command freezes source/graphs and compiles nothing. The kernel wrapper without `--run-kernel` emits only the review manifest. Both final targets run in one fully recursive coqchk invocation; no `-admit` or `-norec` is used. Build completion is distinct from kernel validation and conditional stage acceptance.

The existing verification Makefile defaults to five older original endpoints. Its `original-endpoints` target can accept a manual ENDPOINTS override, but it is not this reproducible fresh-source, corrected-ABI, memory-gated entrypoint. There is no top-level verification CoqProject listing the final3863-module canonical closure; the standalone driver computes that closure from real coqdep output.

The two final targets are `NutProof.OriginalPCAndGPRNormalNetConditional` and `NutProof.IMMemoryNormalNetRunEndpoints`. Their explicit IM/no-exception, startup, DIV, PC-format, guarded actual net-successor and final enabled memory conditions remain part of the claims. Neither rebuilding nor checking these targets proves the deferred20 TLB assertions or promotes a conditional theorem to an unconditional original assertion.

This new entrypoint has received syntax/static and small real-coqdep tests, including Require-only generic ordering and both exact Include repairs on temporary copies. It has **not** been used for a duplicate full rebuild during the active final validation. See `reports/final-clean-clone-rebuild-static-audit.json` for that precise verification limit.

The kernel wrapper walks coqdep only once and then reuses its completed closure manifest after rehashing every source/vo/external artifact. If a separate review command already produced the manifest, add `--reuse-manifest <that-closure-manifest.json> --run-kernel` to the wrapper command; this avoids another dependency traversal while retaining the full recursive coqchk and before/after hash audits. Reuse requires exactly the same verification root, targets, compiler and namespace mappings.
