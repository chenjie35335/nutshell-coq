# Original checker x0 assertion (77)

This proof targets the corrected annotation-preserving low-FIRRTL export, not
the archived disconnected checker model. The original endpoint is
`backend_wbu_checker_assert_20` (Checker.scala:205), generated index 77.

The actual dependency cone contains 13 original drivers. DUT x0 is hard zero;
restored annotation wiring transports it through two node aliases and three
connections to the checker. Commit-valid reaches the reference transition
through two connections. When commit is enabled, the actual reference x0 mux
selects zero, and two more connections bring that value to the checker. The
final original comparison is therefore true. No RF equivalence or reference
history invariant is assumed.

`X0ConnectionEquations.v` extends execution-to-equations reasoning to the
runner's existing `Sfcnct` actions. It uses the existing unique-target and
initial-known-disjoint certificates, readiness, expression locality and
settlement history. Connections retain their actual sink types and apply the
runner's `fit`; no execution filter or additional assumption is introduced.

`X0Cone.v` proves the local 13-driver calculation. `X0TypeEnvironment.v`
certifies the actual wire types, preservation through settlement, and the
canonical enable-expression types. `OriginalX0Assertion.v` transports a real
successful evaluator/run to these facts and the original generated endpoint.
The enable implication uses `fit UInt1(commit) = true`, so it does not assume
an arbitrary frontier word already has the correct width.

`verification/scripts/x0-cone.py` records the actual driver positions,
identifier map, source expressions and model hashes in
`verification/reports/x0-cone.json`. The selected generated AST statements are
also checked by closed Coq list-slice certificates.

All four proof modules compile, and the three execution/endpoint theorems
print `Closed under the global context`. Recursive `coqchk NutProof.OriginalX0Assertion` also passed (exit 0). Validation status is recorded in the compile and kernel-check logs under
`verification/reports/x0-*`. No generated assertion is discharged merely by
this explanatory document.
