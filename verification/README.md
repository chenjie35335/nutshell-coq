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

## Reproduction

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
