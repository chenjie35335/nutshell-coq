# Disabled memory write clock handling

Status: the fix is integrated into the production firrtl2coq checkout. The
home-toolchain tool rebuild and production regression compilation passed.
Production recursive kernel validation of the regressions and success-preservation
theorem passed. In the corrected verification snapshot, all seven original
proved assertions passed recursive kernel checking and generated-file integration.
The production tree is validating the separately split CSR history modules.
The generated model is unchanged.

The native zero-choice diagnostic returns Some for Initial, then None for
Cycle 0 (see mtval-native-run.json). This is evaluation failure, not an
assertion31 counterexample. The stage diagnostic confirms failure code8 (`edge_memories`). Its same-settlement
snapshot contains all15 writers with enable=mask=clock=0, width1, and all
writer inputs known; each actual `C.writes` call returns None. This native
diagnosis is recorded in mtval-stage-run.json, not claimed as a Coq full trace.

Inspection identifies a concrete semantic risk in LoCircuit.writes: it rejects
a writer whose clock is not [true] before checking whether enable or mask is
[false]. Generated memory9624 uses writer clock9587 <- 9566 =
validif(do_enq9610, queueclock9547), and enable9588 <- 9568 selects false when
do_enq is false. Thus zero-choice evaluation of a disabled write can supply a
false clock even while the real module clock is true. Inactive write-port
clock values must not cause an otherwise disabled write to reject the cycle.

The proposed correction checks disabled enable/mask before checking the clock
of an active write. Active writes retain clock, enable, mask, bounds and
conflict checks. Minimal regressions and the actual generated-cone value certificate have
compiled; the isolated tool copy is verification/build/firrtl2coq-memory-clock.
Integration requires rebuilding and checking dependent proof artifacts. Old
successful checks do not by themselves validate the corrected evaluator.

The four isolated corrected-memory regressions passed recursive coqchk with
exit0. Exact tool/source/artifact identities and command are recorded in
memory-clock-isolated-coqchk.md. A separate corrected verification snapshot
under build/memory-clock-worktree is rebuilding the existing original
endpoints. The production tree now uses the corrected semantics. The corrected native
diagnostic returned Some for Initial and cycles 0 and 1. This is diagnostic
evidence, not a kernel-checked full execution witness.
