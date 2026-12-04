# NutShell assertion proofs

This work targets the synchronized, single-issue RV64 NutCore selected by
`FormalSettings ++ InOrderSettings`. I/D/L2 caches and prefetch are disabled;
I/D TLBs remain enabled. The instruction assumption admits I/M/C, the existing
CSR-address whitelist, and MRET/SRET. It is not a no-exception configuration.

The goal is to discharge all original generated assertions, without changing
their statements or adding assumptions. **This goal is not yet achieved.**
Known DUT/reference mismatches and incomplete evaluator support are recorded in
[proof/OBLIGATIONS.md](proof/OBLIGATIONS.md) and
[proof/INVALID-SEMANTICS-PLAN.md](proof/INVALID-SEMANTICS-PLAN.md).

The current priority is original assertions 6–82 (inclusive). Original endpoints
40–43 and 77 in that range, plus 98 and 99, have compiled proofs with recursive
kernel checks: 5/77 in the priority range and 7/101 overall. Auxiliary and
conditional transport lemmas are not included in these counts. The four CSR ID
proofs cover actual initialization, delayed observations and arbitrary successful
execution histories; see [their validation report](reports/csr-id-original-assertions-status.json).
Generated proof-call integration is tracked separately in
[the integration report](reports/csr-id-generated-integration-status.json).
Source-level design candidates and their evidence limits are mapped in
[the 6–82 audit](reports/assert6-82-known-design-obstacles.md).

## Reproduction

On this host, use the independently installed switch at
`/home/chensj/.opam/nutshell-proof`. Its requested package versions are OCaml
4.14.2, Coq 8.20.1, MathComp 1.19.0, and Dune 3.17.2, plus Zarith.
Run commands from the repository root through the environment wrapper:

```sh
sh verification/scripts/with-proof-env.sh coqc --version
sh verification/scripts/with-proof-env.sh make -C verification tool
sh verification/scripts/with-proof-env.sh make -C verification original-endpoints JOBS=32
```

The wrapper selects this switch explicitly and clears inherited Coq/OCaml
library overrides. Installing the switch does not validate the proof sources;
the build and kernel checks below still need to succeed.

`original-endpoints` builds the dependency closure of the seven currently
implemented original assertions. CSR ID assertions 40–43 live in separate
`CSRIdAssertion40.v` through `CSRIdAssertion43.v` files so their type certificates
and final proofs can compile concurrently after shared dependencies finish.
`OriginalCSRIdAssertions.v` preserves the original public names as aliases.
The generated model and assertion statements are unchanged by this split.

`execution-prefix` restores the initial-settlement prefix and its checkpoint
dependencies using the same parallel build. Checkpoint advancement remains
sequential because each segment consumes the preceding segment's state.
The advancement, compaction, and finish scripts accept `--memory-gib` and
`--timeout` (seconds), retaining defaults of 12 GiB and 600 seconds. On a host
with sufficient available memory, pass larger limits explicitly, for example
`--memory-gib 64 --timeout 3600`. These limits are recorded in each build report.
Before resuming, check the last compiled compact checkpoint and supply matching
`--start` and `--consumed` values; the finish script's defaults do not establish
that its starting checkpoint exists. A finished initial-settlement prefix alone
does not prove a complete run or an assertion.

The ongoing misa work has a separate `misa-local` target for its dependency
closure and recursive kernel checks. These local certificates and cycle
contracts do not discharge original assertion 44. Their checked scope and
remaining architectural correspondence obligations are recorded in
[the local validation report](reports/misa-local-validation.json) and
[the write-scope audit](reports/misa-write-scope.md).

The `firrtl2coq` checkout comes from the requested `lyc-fix-prop` branch.
Local tool corrections are recorded separately under `proof/tool-*.md`.

```sh
mill --no-server chiselModule.runMain top.EmitNutCoreCoq
cd verification/firrtl2coq
coq_makefile -f _CoqProject -o Makefile
make -j4 src/Extract.vo src/LoFormalVerification.vo src/LoFormalExecutionFacts.vo
cd src/ocaml
dune build bin/main_lo.exe
cd ../../../..
python3 verification/scripts/generate.py
python3 verification/scripts/check-generated.py
```

The exporter explicitly preserves submodule assumptions and flattens the top.
Unreachable original modules left behind by FIRRTL Flatten are omitted only
after checking that the resulting top contains no instances. The resulting
top has 101 assertions and one assumption. None are silently dropped.

`NutCore.v` is generator output. `baseline/NutCore.v.gz` preserves the exact
unproved baseline. The only permitted later edits to `NutCore.v` are replacing
an assertion's single `Admitted.` line with its proof invocation. The checker
script enforces this restriction. `proof/NutCoreModel.v` is the byte-identical
definition prefix, allowing proofs to avoid importing admitted endpoints.

`reports/generation.json` binds revisions, source changes, model hashes, source
locations, and all obligations. Counts are coverage inventories, not proof
certificates. Successful compilation of the definition prefix likewise does
not prove an assertion or establish that the modeled circuit can execute.

The LoCircuit path uses its explicit forced-reset/zero initialization policy.
The new LoFormalCircuit API quantifies invalid values by cycle, instance and
expression site; generation uses `main_lo --formal`. A failed run or a fixed
zero choice must not be used to claim ISA consistency. The generated small-circuit
counterexample regression (`scripts/test-formal-generator.py`) checks this policy
through the actual generator and kernel. Full NutCore execution nonvacuity remains
an open obligation. Existing riscv-mini execution proofs
use another evaluator; arithmetic facts can transfer, but execution histories
need a proved adapter.
