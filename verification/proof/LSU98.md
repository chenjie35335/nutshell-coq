# Original LSU assertion 98

The proof targets the current export with BoringUtils wiring annotations, not
its archived predecessor. Low FIRRTL SHA256:
`e66e46cb339a66abf2ba46b3e7da1aacf00da0c1ee2f7b3e86d5ed8aba2369a4`.
Generated model prefix SHA256:
`63a3b29b066b1facaec134996ccefec3150922de3913c5265893710b3f41f3b4`.

`OriginalLSUAssertion.nutcore_assert98` proves the actual generated predicate
`lo_assert_backend_exu_lsu_assert_98` for every successful `generated_lo_run`,
under the generator's exact original theorem interface. Its assumptions audit
is **Closed under the global context**. The generator's assumptions-along-trace
premise is accepted and unused: no restriction on the atomic function is needed.

The actual predicate is reference 44908. The exact dependency slice contains
21 generated nodes at positions 17852–17865 and 17896–17902. Its frontier is
function wire 41569 and valid wire 41573. The local finite proof treats their
values as arbitrary; it does not assume that any request classifications are
exclusive. It uses the actual repeated function comparisons and actual AND/OR
nodes to prove the checker Boolean tautology.

The execution bridge obtains a real settlement snapshot, uses the proved
actual pending-target uniqueness/disjointness certificates, and derives every
selected node equation from successful settling. A generic type frame proves
that only Snode execution updates the type environment. The actual model has
no Snode targeting valid wire 41573, whose declared initial type is UInt1.
The store result is therefore derived from execution, not posited as a premise.

The original property evaluator uses a separate canonical type reconstruction.
`LSUTypeEnvironment` proves reference 44908 is UInt1 in that reconstruction.
The certificate splits the actual generated chunk tree at chunk 139, computes
only the seven checker nodes, and checks that subsequent chunks do not redefine
44908. No full-environment equality between runtime and canonical types is
assumed or needed.

Validation completed:

- `lsu-cone.py --check`: exact AST/position/hash certificate.
- `LSUClassificationCone.v`: coqc success; 3 assumptions audits Closed.
- `LSUTypeEnvironment.v`: coqc success; 4 assumptions audits Closed.
- `OriginalLSUAssertion.v`: coqc success, observed process exit 0; 3 assumptions
  audits Closed. Log: `verification/reports/lsu-original-compile.log`.

The parent integration owns replacement of the generated admission and the
final recursive coqchk over the integrated module. This note does not claim
successful execution of a full trace, nonvacuity of the evaluator interface,
ISA refinement, or completion of the other generated assertions.

Frozen proof source SHA256:

- LSUClassificationCone.v:
  `c055ef2c2b4b536523f17d8ecbac32c4dce4c936d47a452987eeeb3fa9cfd39d`
- LSUTypeEnvironment.v:
  `c44d344b853d0d440f8663eaa62735a3fad6139a391bfb668acb1c8a50b5b125`
- OriginalLSUAssertion.v:
  `8121446e33195ca2c736d6be7f5d9067004cb141552c6c6bf8eefc8685263ac5`
