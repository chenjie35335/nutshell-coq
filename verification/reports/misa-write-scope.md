# Assertion 44: writable misa scope

Source inspection on the current checkout confirms that a constant-value
history proof, as used for CSR ID assertions 40–43, is insufficient for misa.

- `src/main/scala/nutcore/backend/fu/CSR.scala` maps misa with
  `MaskedRegMap(Misa, misa)`. Despite the adjacent comment saying MXL and EXT
  are not changeable, `src/main/scala/utils/RegMap.scala` defaults to an all-one
  write mask and the identity write function. Its update is enabled by `wen`
  and matching write address.
- The reference's `CSRInfo("h301")` likewise defaults to an all-one write
  mask and identity write function in
  `riscv-spec-core/src/main/scala/rvspeccore/core/spec/instset/csr/CSR.scala`.
- Therefore this inspection does not establish a write-mask mismatch between
  DUT and reference. Nor does matching defaults establish assertion 44:
  write enable, write data, initial value and checker observation timing must
  still be related over actual successful execution histories.

Next obligation: extract both generated misa register drivers and the delayed
checker observations, then derive a joint update invariant using actual CSR
instruction and operand correspondence. Do not replace this with a constant
invariant or assume CSR writes absent. No generated-model counterexample,
ISA conformance result, or new completed assertion is claimed by this note.

## Local Coq facts now compiled

`proof/MisaWriteMask.v` extracts statement 19074 and proves its expression
evaluates to 64 one bits for any store/type environment.
`proof/MisaUpdateExpressions.v` extracts DUT statements 19479/21456 and
reference statements 51689/54562. It proves their mux evaluation equations
under explicit 64-bit branch-type premises, preserving the actual signal IDs.
All four mux lemmas compiled with `Print Assumptions` reporting closure under
the global context. These facts do not discharge the type premises on actual
executions, relate the selector signals, or prove architectural correspondence.
