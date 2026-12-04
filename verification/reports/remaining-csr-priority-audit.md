# Remaining CSR priority audit

Read-only source/AST audit; no compilation, original assertion discharge, or reachability proof is claimed. Excludes the active 40–43 ID-register chain.

## Findings

No additional unconditional constant-zero CSR family was found. Every remaining compared DUT register has a real write path. The smallest next semantic family is scratch/counter-enable (20, 38, 28, 36): ordinary CSR write/hold/reset and no separate trap-side assignment in the DUT source. They still require operand, privilege legality, event timing, and delayed-result correspondence; their equality cannot be inferred from reset alone.

- Assertion 44 (`misa`) is writable: CSR.scala:434 uses default-writable `MaskedRegMap(Misa,misa)` despite the adjacent “not changeable” comment. RegMap.scala:44,50 supply full write mask and write assignment. Actual FIRRTL:21038 has `__GEN_18 = mux(__T_106, __misa_T_3, misa)`, and line 23069 selects reset versus that result. The reference also declares `CSRInfo("h301")` at CSR.scala:141 and has explicit next-misa write arithmetic at FIRRTL:47546 onward. Do not reuse the zero-ID invariant for 44. This identifies a misleading source comment, not a proved DUT/reference mismatch.
- Assertions 21/35 (`mip`) compare the software `mipReg` delayed result. CSR.scala:487–493 has a second `fixMapping` with Mip mask `0x77f` and Sip mask `0x222`. FIRRTL:21259,21266,23068 encode those writes. External interrupt inputs feed `mipWire` separately; neither makes mipReg constant.
- Duplicate comparison operands exist for 21/35, 22/34, and 23/39. Their generated reset guards are separate alias nodes of the same checker reset. A proved predicate/enable transport can discharge each second endpoint after the first, but syntactic operand equality alone is not yet that proof.

## Complete remaining map

| Assert | CSR | DUT comparison node | Reference comparison node | DUT registers (delayed, current) |
|---|---|---:|---:|---|
| 11 | pmpaddr3 | 8471 | 8921 | 41852, 41851 |
| 12 | pmpaddr2 | 8473 | 8924 | 41854, 41853 |
| 13 | pmpaddr1 | 8475 | 8927 | 41856, 41855 |
| 14 | pmpaddr0 | 8477 | 8930 | 41858, 41857 |
| 15 | pmpcfg3 | 8479 | 8933 | 41860, 41859 |
| 16 | pmpcfg2 | 8481 | 8936 | 41862, 41861 |
| 17 | pmpcfg1 | 8483 | 8939 | 41864, 41863 |
| 18 | pmpcfg0 | 8485 | 8942 | 41866, 41865 |
| 19 | satp | 8487 | 8945 | 41868, 41867 |
| 20 | sscratch | 8489 | 8948 | 41870, 41869 |
| 21 | mip | 8511 | 8951 | 41890, 41889 |
| 22 | mie | 8509 | 8954 | 41888, 41887 |
| 23 | mstatus | 8525 | 8957 | 41902, 41901 |
| 24 | stval | 8491 | 8960 | 41872, 41871 |
| 25 | sepc | 8493 | 8963 | 41874, 41873 |
| 26 | stvec | 8495 | 8966 | 41876, 41875 |
| 27 | scause | 8497 | 8969 | 41878, 41877 |
| 28 | scounteren | 8499 | 8972 | 41880, 41879 |
| 29 | mideleg | 8513 | 8975 | 41892, 41891 |
| 30 | medeleg | 8515 | 8978 | 41894, 41893 |
| 31 | mtval | 8503 | 8981 | 41882, 41881 |
| 32 | mcause | 8505 | 8984 | 41884, 41883 |
| 33 | mepc | 8507 | 8987 | 41886, 41885 |
| 34 | mie | 8509 | 8954 | 41888, 41887 |
| 35 | mip | 8511 | 8951 | 41890, 41889 |
| 36 | mcounteren | 8517 | 8994 | 41896, 41895 |
| 37 | mtvec | 8519 | 8997 | 41898, 41897 |
| 38 | mscratch | 8521 | 9000 | 41900, 41899 |
| 39 | mstatus | 8525 | 8957 | 41902, 41901 |
| 44 | misa | 8535 | 9017 | 41912, 41911 |

## Proposed families and minimal obligations

1. **20/38, 28/36:** sscratch/mscratch/scounteren/mcounteren. Establish actual CSR write selector, instruction operand/immediate, old-value reads for set/clear, legality, reset, and per-cycle hold. Relate DUT current plus pending CSR effects and result-delay register to reference current/next at commit. The set/clear path needs old CSR equality in addition to operand equality.
2. **11–18, 26/37:** PMP configuration/address and stvec/mtvec use ordinary mapped writes in the current implementation. Extend the same generic register family after checking exact reference masks and instruction branches; current source uses plain CSRInfo for these. PMP permission/spec correctness is a separate claim from equality of these two implementations.
3. **29/30:** mideleg/medeleg add masks 0x222/0xbbff; these registers affect event handling, so preserve them in the eventual joint event invariant.
4. **22/34, 21/35:** mie/mip add S-mode aliases and masks; mip uses the separate write map noted above. Prove one actual field relation plus duplicate-assert transport.
5. **19:** satp requires allowed mode 0/8 write filtering, flush timing and translation state. Do not assume Bare globally.
6. **24/25/27, 31/32/33, 23/39:** trap values/EPC/cause and mstatus need automatic trap/return updates, priority, privilege transitions and exact event correspondence, in addition to software CSR writes.
7. **44:** misa is a stateful CSR write family, with nonzero reset value and decoder/alignment effects. It cannot be promoted to a constant just because a comment calls it unchangeable.

## Existing reusable proof interfaces

- `RFInitializationBase.initial_evaluation_register_zero`: actual Initial current/next base for inactive-self declarations; add target declaration certificates. Nonzero hardware reset values do not justify changing this Initial theorem or pretending external reset occurred.
- `ActualRegisterLane.lane_driver_value`, `lane_current_carry`, `lane_reference_connection`, `lane_type_from_frame`: actual per-edge driver, next-to-current and typed alias transport.
- `ParameterizedRFTransitionCone`: shared typed expression and register transition machinery; reuse rather than repeat large evaluator expansion.
- `GeneralCommitObservation.reference_instruction_two_views_general`, `valid_commit_observation_general`, `reference_valid_two_views_boolean/reset`: actual instruction/valid phase transport. These do not prove CSR write-data or architectural state correspondence.
- `IBFHistory.ibf_successful_run_inductive_invariant`: real Initial/step lifting once base and step are proved; no external Step assumption.
- `CSRIdSemantics` supplies alias/equality reasoning specialized to zero. General stateful CSR equality needs an arbitrary-width/value version and real register relation; its zero conclusions are not reusable by fiat.
- Existing shared catalog `ReferenceMISAConcrete` is 32-bit and proves concreteness/transport, not this 64-bit writable-misa consistency. A node-number substitution is insufficient.
- `ReferenceRFSharedValidSelect` is an example of actual valid/hold selection transport but is an RF module, not an already proved CSR adapter.

## Evidence identities

- `verification/NutCore.v` SHA256 `9885cd052069d2152861b3aeb70b61db09f537e453c47476542be4b6b66d0d11`
- `verification/NutCore.lo.fir` SHA256 `e66e46cb339a66abf2ba46b3e7da1aacf00da0c1ee2f7b3e86d5ed8aba2369a4`
- `src/main/scala/nutcore/backend/fu/CSR.scala` SHA256 `bc89374a196570f374bf71cb7842e087b54a8a079d0b930b7c5f3e3cc9e4613d`
- `src/main/scala/utils/RegMap.scala` SHA256 `c39ac8e2483138c8a603787c23ac9e4298004af90d8ece5038a1d21f221a2747`
- `riscv-spec-core/src/main/scala/rvspeccore/core/spec/instset/csr/CSR.scala` SHA256 `894ec1c19759219415293e834c66778d1530fca0bc5d67181dad0f56e8abb446`
