# Successful Low execution yields final node equations

The formal runner's local worklist was factored into named `settle_action` and
`settle` functions, with exactly the original child-evaluation closure, schedule,
phase/path/choice identities, types, state and memory helpers. The change adds no
filter, assertion premise or execution-domain restriction. All prior executable
formal-runner regressions passed after the refactor.

`LoFormalExecutionFacts.v` proves actual successful settlement preserves existing
known keys, and frames store/type lookups outside the remaining actions'
conservative syntactic write footprint. Memory-read and instance-output copying
are proved separately; instance footprints conservatively include all ports.

`LoFormalNodeEquations.v` derives an instrumented history from successful
`R.settle` execution. The original pending statements and the executed statements
are permutations; no statement is discarded. The proof preserves uniqueness of
remaining targets and disjointness from known keys. Ready expression references
are therefore stable after their use, and a node's own sink is not rewritten.
Expression type/value locality transports the actual expression result to the
final store and final type environment, using the same explicit invalid choices.

The main endpoint is `successful_settle_node_equations`. Its additional premises
are solely structural facts about the actual circuit:

```coq
List.NoDup (pending_targets todo)
targets_disjoint_known todo known
```

Here `pending_targets := List.flat_map ExecutionFacts.action_targets`; disjointness
states that no pending write target is already a known input/register. These
premises must be discharged for the actual AST, not assumed as new run conditions.
The theorem concludes the exact typed driver equation for every original pending
`Snode sink body`, including the inferred type, `formal_value` and `fit` operation.
It does not assume any checker assertion or equality between DUT/reference state.

`LoFormalSnapshots.v` proves `eval_module_settlement_snapshot`: actual evaluator
success produces the root state plus the genuine initialization and named settle
equations that produced its `current_values`. Its `eval_module_node_equations`
endpoint combines that decomposition with the preceding structural theorem.
The final type environment is existentially recovered from execution; agreement
with a separately completed static type environment requires its own adapter.
For a predicate that is only an `Eref`, the stored bit value can instead be
transported independently, with the predicate's static type checked separately.

Compilation with Coq 8.20.1 succeeded. The printed assumptions of the node
history/locality/final-equation endpoints and both snapshot endpoints were all
`Closed under the global context`. These are tool execution bridges, not a claim
that all NutShell checker assertions have been proved. Recursive kernel checking of both
`firrtl.LoFormalNodeEquations` and `firrtl.LoFormalSnapshots`, including their
recursive dependencies, also completed with exit 0. Source identities and scope
are bound in `verification/reports/tool-node-equations.json`.
