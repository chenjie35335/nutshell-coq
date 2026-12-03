# Paired statement cache for segmented evaluation

`PairedLoSegments.paired_advance` has exactly the same arguments and result type
as `FastLoSegments.indexed_advance`. On entry to a positive-length segment it
maps each remaining statement ID to `(id,code id)`. The internal scan reads the
cached statement, retains the original first-ready choice and skipped-item
order, and calls the unchanged formal `settle_action`. On return it erases the
cached statements, leaving the original indexed checkpoint representation.
A zero-length segment returns its input immediately.

`paired_advance_correct` proves exact equality with indexed advance for every
choice function, phase, path, module/memory/read/child context, code mapping,
step count and indexed state. There are no cache-agreement, reachability or
successful-execution premises. Failure, register/type/store values, produced
known keys, cache and children are unchanged. `paired_choose_map` and
`paired_loop_prepare` prove the first-ready and iteration transport steps.
No statement equality decision or reordered worklist is introduced.

The main module compiled with observed exit 0 and three Closed assumptions
audits. `TestPairedLoSegments.v` also compiled with observed exit 0 and four
Closed audits: a ready invalid assignment after a blocked connection, the
subsequent blocked failure, rejection of a malformed choice, and preservation
of skipped duplicate IDs. Logs are `paired-segments-compile.log` and
`paired-segments-regression.log` under `verification/reports`.

This is a semantic-equivalence result, not a measured speedup claim. Eager
mapping of all remaining IDs at segment entry has a fixed cost. The execution
agent is measuring the actual later NutCore segments separately; comparing
segments with different starting states does not establish a speedup. The
main module is frozen so those measurements and checkpoint proofs can reuse
its exact compiled identity.
