# IBF101: actual local countermodel and remaining reachability obligation

## Current result and trust boundary

The original assertion is **not proved**. The actual IBF-local combinational
cone has a closed Coq countermodel: all selected real driver equations hold,
its actual assertion enable evaluates to true, and its actual predicate to
false. This refutes a proof based only on those local equations. It does not
establish that a successful complete `generated_lo_run` reaches the witness.
No memory/bus stability, predictor accuracy, or `pnpcIsSeq=true` assumption has
been introduced.

The audit uses the current export with BoringUtils wiring annotations:
model prefix SHA256 `63a3b29b066b1facaec134996ccefec3150922de3913c5265893710b3f41f3b4`.
`verification/reports/ibf101-cone.json` records every selected AST expression,
position, ID, source name, and the eight true frontier signals. Its 46 nodes
include the real instruction-selection, compressed-length, effective-offset,
flush-condition, reset-enable and predicate logic. `pcOffset`, `isRVC`, and
`flushIFU` are computed nodes, not independently chosen witness inputs.

## Exact source obligation

`src/main/scala/nutcore/frontend/NaiveIBF.scala:57–59` computes

```
flushIFU = (state == idle || state == extra)
           && pcOffset == 6 && !isRVC && !brIdx(2)
           && in.valid && !brIdx(3)
assert(!flushIFU)
```

The actual enable masks reset but does not mask `io.flush`, downstream ready,
or an assumed-correct branch prediction. The state transition to `waitnext`
on a special instruction occurs at the edge, after this assertion's pre-edge
observation. That transition does not by itself make the current assertion true.

## Checked local witness

`IBFLocalCountermodel.v` uses exactly these frontier values:

| Actual signal | ID | Width | Value |
|---|---:|---:|---|
| frontend_ibf_state | 51294 | 2 | idle = 0 |
| frontend_ibf_pcOffsetR | 51292 | 3 | 0 |
| frontend_ibf_specialInstR | 51284 | 16 | 0 |
| frontend_ibf_io_in_bits_pc | 46566 | 39 | 6 |
| frontend_ibf_io_in_bits_instr | 46568 | 64 | 3 shifted left by 48 |
| frontend_ibf_io_in_bits_brIdx | 46500 | 4 | binary 0010 |
| frontend_ibf_io_in_valid | 46570 | 1 | 1 |
| frontend_ibf_reset | 46571 | 1 | 0 |

The selected instruction halfword at offset 6 has low bits `11`, hence is a
32-bit instruction. `brIdx(2)=0` and `brIdx(3)=0` make it a special nonsequential
case. The witness uses the actual reset state, rather than an invalid FSM
encoding. All frontier widths and all selected node equations are checked.

Theorems, compiled with observed exit 0 and assumptions audit Closed:

- `ibf101_actual_ast`: the slice consists of actual generated statements.
- `ibf101_counter_satisfies_every_actual_node_equation`: every selected Snode
  satisfies `LoFormalNodeEquations.final_node_equation`, for arbitrary symbolic
  choices, phase and instance path.
- `ibf101_counter_has_true_enable_false_predicate`: actual expressions 101
  evaluate to true enable and false predicate on that typed store.

This is not a claim that the omitted upstream queue/cache/predictor equations
hold, nor that the frontier witness arises in a complete trace. It is not a
counterexample produced by running the complete generated model.

## Source-guided candidate history and invariants

There is a concrete reason not to replace the missing invariant by
`pnpcIsSeq=true`. `IFU.scala:343–349` explicitly produces false `npcIsSeq` for
normal taken predictions and crossline continuation. `BPU.scala:367` writes
`brIdx = Cat(pcOffset6 && !isRVC, pc(1), !pc(1))`. A BTB entry trained on an RVC
branch at PC offset 6 therefore stores binary `010`. The hit guard at
`BPU.scala:319` excludes a prior offset-0 branch when starting at offset 2; it
does not exclude this `010` entry at offset 6. With a valid hit,
`BPU.scala:419` can expose `010`, and the IFU emits `0010` with nonsequential
metadata. If returned instruction data now has a 32-bit instruction at that
halfword, the checked local witness describes the resulting IBF condition.

This is a source-level candidate path, not a proved complete reachable trace.
In particular, a proof would have to connect the trained BTB entry, request PC,
cache response metadata and data, queue entry, and IBF state across real cycles.
The top-level inputs do not include a metadata wire that can simply be chosen
as the witness: instruction-cache request metadata is carried internally.

Necessary useful invariant families are:

1. For a valid BTB prediction, its branch-position encoding corresponds to the
   latched request address; reset/flush and SRAM-read timing are accounted for.
2. Each cache/TLB response's PC and prediction metadata correspond to the right
   accepted request, including redirects and crossline requests.
3. Each valid IBF input queue entry carries its own instruction data and
   metadata; dequeue stalls preserve both, and flushing removes stale entries.
4. In idle/extra, offsets already consumed before the current offset do not
   pass a predicted branch; advancing offset obeys the actual RVC/32-bit decode.
5. Crossline continuation metadata is paired with waitnext/thenj, rather than
   a fresh idle/extra special instruction.
6. To rule out the particular `0010` witness, explain why a prediction trained
   as RVC cannot be paired with a current 32-bit instruction at offset 6. The
   model currently has no proved instruction-memory stability or predictor
   instruction-length agreement theorem. This cannot silently become an
   environment assumption.

One-hot or nonzero branch-position metadata alone cannot exclude the witness:
`0010` already has those properties. Safety of the FSM encoding alone cannot
either: the witness is idle.

## Actual execution interfaces and exact missing proof

Existing closed tools provide:

- `LoFormalSnapshots.eval_module_settlement_snapshot`: a successful module
  evaluation exposes the real initial/register initialization and settle call.
- `LoFormalNodeEquations.successful_settle_node_equations`: static uniqueness
  and disjointness yield final combinational node equations.
- `LoFormalExecutionFacts`: store/type frames and final root/count results.
- `LoRunObservation.successful_run_observation`: lifts properties that hold for
  **every** successful module evaluation, including arbitrary previous states.

The last interface is intentionally too strong for a reachable-state invariant.
`IBFHistory.v` now proves `ibf_successful_run_inductive_invariant` directly from
`run_circuit`/`execute_samples`. Its two explicit adapter obligations are:

```
Initialize: actual resetting eval from [] succeeds -> Inv Initial initial
Step: Inv previous_phase previous
      -> actual next-cycle eval from previous succeeds
      -> Inv (Cycle index) next
```

Both the lifting theorem and its sample-iteration lemma compile with observed
exit 0 and assumptions audits Closed. These are generic execution facts; they
do not discharge the processor-specific adapter obligations above. Missing are
actual next-register/queue/cache/BTB transition contracts and their joint
initialization and preservation proof, or alternatively a complete successful
trace demonstrating the candidate failure. No original 101 admission should
be replaced until one of those outcomes is established.

## Validation artifacts

- `verification/reports/ibf-counter-compile.log`: countermodel coqc, 3 Closed.
- `verification/reports/ibf-history-compile.log`: real-history lifting coqc,
  2 Closed.
- No parallel recursive dependency coqchk was launched; parent integration
  controls that audit.
- IBFLocalCountermodel.v SHA256:
  `54bc846e7cb6f5b94a8d48bcb3260bcb53fd9283dd97fe6718f24b07ef3d883a`.
- IBFHistory.v SHA256:
  `a57b626de0788aad8e14b070781803597b3020b53bbd4b90d980f1f89fa9fcb3`.
