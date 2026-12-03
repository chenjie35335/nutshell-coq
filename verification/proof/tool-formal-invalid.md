# Explicit invalid choices in Low circuit execution

Baseline `firrtl2coq` (`lyc-fix-prop`, `13b46e1`) cannot execute `Sinvalid`:
its combinational scheduler returns `None`. Its legacy expression evaluator also
does not quantify over false `validif` results. The deterministic API remains
available unchanged; `LoFormalCircuit.v` adds a companion formal runner using
the checked `LoFormalExpr` evaluator.

`LoFormalCircuit.LoFormalCircuit.run_circuit choices circuit inputs` has explicit
`LoFormalExpr.invalid_choices`. A choice is indexed by initialization/cycle phase,
hierarchical instance path, invalid sink or expression root/child path, and type.
`Sinvalid` requests a width-checked choice at `SinkSite sink`. Nodes, connections,
reset conditions and reset values call the monadic expression evaluator at their
separate structural roots. Invalid register drives commit to next-state registers.
No choice is allocated according to scheduler order or total trace length.

The runner retains the legacy circuit AST, known-signal worklist scheduling,
single edge/current-next boundary, forced-reset/zero initialization policy and
memory helpers. It reuses the patched `initialization_reset` and `supported`
predicates. Unsupported constructs and malformed input/choice widths still fail
explicitly. This is not a proof that an arbitrary large circuit always executes.

Initialization uses phase `Initial`. Sample k uses `Cycle k`; `execute_samples_append`
proves history extension continues with index `index + size prefix` rather than
resampling old sources. `observation_phase inputs` is `Initial` for the empty
trace and `Cycle (length-1)` otherwise. Assertions/assumptions must use that same
phase and instance path when evaluating property expressions.

`TestLoFormalCircuit.v` runs actual circuits and checks:

- an invalid wire can be 41 or 73, rather than only zero;
- incorrect choice widths are rejected;
- separate nested validif sites produce separate byte values;
- initialization, cycle 0 and cycle 1 have distinct stable phases;
- two instances of one module can choose independent invalid values;
- an invalid register drive appears at the following cycle, not the current one.

The expression library separately proves every width-correct word is selectable
under a well-formed policy. The runner exposes `invalid_register_drive` as a
general local propagation theorem, without adding a global axiom.

These tool regressions are not proofs of the NutShell assertions.

Validation completed with Coq 8.20.1:

```sh
coqc -w -all -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/LoFormalCircuit.v
coqc -w -all -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/TestLoFormalCircuit.v
coqchk -silent -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl firrtl.TestLoFormalCircuit
coqc -w -all -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl src/LoFormalExecutionFacts.v
```

Every command exited 0. The tested endpoints and execution-summary theorems
reported `Closed under the global context`. `LoFormalExecutionFacts.v` proves
from actual successful execution that the root instance exists in the final
state, the recorded cycle count equals input length, and nonempty prefixes use
the corresponding final cycle phase. These conclusions do not assume additional
checker equations or assertions. Source hashes and the exact validation scope
are in `verification/reports/tool-formal-circuit.json`.

## Public settlement and checked frames

The original local worklist closure was factored without new tests/filters into
`settle_action` and `settle`, parameterized by the same child evaluator closure.
The previous executable regressions still pass. `LoFormalExecutionFacts` now
proves successful-settlement known-key monotonicity, read-memory/output copying
frames, and store/type frames for keys outside the remaining actions' conservative
syntactic footprint. These are source-derived structural obligations, not added
run conditions or assertion premises. The footprint includes all instance ports
conservatively and actual sink/read-data keys for the other actions.

The frozen refactor and these facts passed recursive
`coqchk ... firrtl.TestLoFormalCircuit firrtl.LoFormalExecutionFacts` (exit 0).
All printed theorem assumptions remain closed.
