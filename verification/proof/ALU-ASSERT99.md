# Original ALU encoding assertion

## Corrected export

After restoring wiring annotations, `NutCoreModel.v`, `NutCoreStatic.v`,
`ALUEncodingCone.v`, `ALUTypeEnvironment.v`, and `OriginalALUAssertion.v` have
been recompiled successfully against the corrected model. The predicate is now
node 45520. The endpoint and both intermediate evaluation theorems report
`Closed under the global context` in `reports/corrected-original-alu-compile.log`.
Generated line 66306 has been replaced with the exact proof invocation;
`check-generated.py` reports 100 remaining admissions. Integration compilation
and recursive `coqchk` are running, with logs prefixed `corrected-`.
The validation logs described below without that prefix concern the archived
pre-wiring-fix model; they must not be used as validation of the corrected model.

`OriginalALUAssertion.nutcore_assert99` proves the exact generated assertion
`lo_assert_backend_exu_alu_assert_99_valid`. Its premises remain the original
successful formal run and original assumptions-along-trace predicate. The proof
actually establishes the encoding predicate independently of the instruction
assumption. Arbitrary invalid choices remain universally quantified.

The proof derives node equations from actual successful module evaluation,
using the checked pending-target uniqueness/disjointness certificates and the
sample-key theorem. It applies the seven-node ALU encoding cone, proves the
canonical checker type, and transports the property through the real root
instance and final observation. It does not assume the checker result or a
pipeline invariant. This internal encoding property is not ISA refinement.
Full-model execution nonvacuity remains a separate open obligation.

## Conversion bottleneck and correction

`nut_initial_known` is a short alias for the input identifiers concatenated with
`reg_ids lo_module_0_stmts`. During conversion against that expression, the
original proof application spent a long time reducing the concrete circuit
instead of unfolding the alias first. A small isolated experiment reproduced
this even with a reflexive equality. With

```coq
Strategy -100 [nut_initial_known nut_pending].
```

the equality and disjointness transport compiled immediately (0.001 seconds for
the transport application in `reports/alias-strategy.log`). This is a reduction
priority change, not a semantic change or an unchecked proof cast. Broad
`inversion` of the final `Some` equality also hit stack overflow in the large
context; applying the generic `Some_inj` lemma avoids inspecting that context.

## Validation

- `OriginalALUAssertion.v`: `coqc` exited 0;
  `reports/original-alu-strategy-compile.log` records all three exported theorems
  as `Closed under the global context`.
- `NutCore.v`, compiled with `-require NutProof.OriginalALUAssertion`: `coqc`
  exited 0; `reports/generated-alu-integration.log`. The generated endpoint
  applies and checks the proof against its own definitions.
- `Print Assumptions lo_assert_backend_exu_alu_assert_99_valid` also reports
  `Closed under the global context` (`reports/generated-alu-assumptions.log`),
  so this endpoint does not depend on the remaining admitted assertions.
- `scripts/check-generated.py`: exactly line 65152 replaced; 100 admissions
  remain. No generated definitions, statements, imports or assumptions changed.
- Recursive independent `coqchk` is running; its result is not yet claimed.

The relevant Makefile targets are `original-alu` (after imported helper modules
have been built), `generated-proof`, and `check-generated`. The proof is loaded
through the compiler command line so the generated file's imports stay exact.
