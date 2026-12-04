# misa write alignment: remaining history and a privilege-gating candidate

This is source/AST analysis, not a completed assertion or reachable counterexample.

## Actual DUT update

`CSR.scala:460–482` uses `src2(11,0)` as CSR address. `wdata` is one of
src1, old|src1, old&~src1, zimm, old|zimm, old&~zimm for the six CSR forms.
The mapping enable is `wen && !isIllegalAccess`; illegal access includes
`priviledgeMode < addr(9,8)`. EXU.scala:69 passes CSR FU valid; lines74/76
assign `isBackendException := false.B` in the instantiated source.

Generated statements (suffix of `lo_module_0_stmt_`):
- 19294: 44054 = 44056 OR 44055 (end of six-way write-data selection).
- 19295: 43706 = 44054.
- 19315: 43314 = 44040 AND 44039 (wen path).
- 19328: 43316 = 44028 OR 44027 (illegal-access path).
- 19329: 44026 = (43316 == 0).
- 19330: 43804 = 43314 AND 44026.
- 19473: 43908 = (43683 == 0x301).
- 19474: 43903 = 43804 AND 43908.
- 19479: 41985 = mux 43903 43902 41911.

The full-mask fact and register update certificates already exist, but neither
proves instruction/source-operand identity with the reference.

## All reference CSR forms at source level

`ZicsrExtension.scala:82–145` supplies six forms. CSRRW writes `now.reg(rs1)`;
CSRRWI writes zero-extended rs1 field. CSRRS/CSRRC write read-value OR/AND-NOT
`now.reg(rs1)` only when rs1 index is nonzero. CSRRSI/CSRRCI use the same
operations with zero-extended rs1 field and suppress writes when that field is
zero. Thus zero-source suppression is not itself a misa value mismatch when
both sides have equal old values: the DUT's OR/AND-NOT with zero preserves it.

`CSRSupport.scala:58–86` applies the selected CSR write function and mask.
For misa both are identity/all-one. This covers source-level forms, not a
proved exhaustive classification of the generated alternative tree15323.
Generated misa branch15928 compares address15513 with0x301 and branch15927 is
its write-data expression; other branches still require explicit extraction.

## Concrete privilege-gating discrepancy candidate

`ZicsrExtension.scala:67–79` computes both `isIllegalMode` and
`isIllegalWrite`, raises an exception on illegal access, but **returns only
isIllegalWrite**. The callers gate `csrWrite` with `!wen(...)`. For misa0x301,
address bits11:10 are00, so isIllegalWrite is false even in U/S mode. Therefore
these source assignments still write misa when a lower-privilege access raises
an exception. DUT instead gates its mapping with `!isIllegalAccess` and holds
misa in that case.

`RiscvCore.scala:141–159` invokes CSR execution then `tryRaiseException`.
`ExceptionSupport.scala:131–303` updates trap state (status, epc, cause, tval,
privilege, PC), with no misa override or whole-next-state rollback found.
This is stronger than a hypothetical mask mismatch, but is not yet a generated
execution counterexample. A candidate sequence enters U/S using mstatus/mepc
and MRET, then executes a legal-encoding CSRRWI to misa with an immediate
changing its old value. The frontend permits CSR encodings by whitelist
(Frontend.scala:120–136), not by current privilege. Full reachability, legal
trace assumptions, trap timing, and checker enable must still be checked.
Do not add a machine-mode-only assumption to hide this path.

## Reuse and shortest next path

`ReferenceInstructionCommitGeneral.reference_instruction_from_commit_register_general`
relates reference instruction9773 to commit register8387, with explicit fits.
`DUTIssueInstructionContract.issue_instruction_two_views` relates issue stages.
The available operand-history endpoints in `DUTADDOperandHistory` and
`DUTQueueADDOperandHistory` are ADD-specific; they are not CSR operand alignment.
`EXWBCheckerTokenHistory.execute_nonempty_samples_tokens` can carry token order,
but does not by itself equate CSR source data or architectural CSR state.

The needed invariant relates the outstanding CSR token, its issue instruction,
FU op/address/source operand, old misa and privilege, delayed DUT41912, and
reference9697 at the checker advance. It must cover reset, bubbles, stalls,
flush/trap and six CSR forms. Same-cycle equality of raw writes is not the goal:
DUT updates in EXU while the checker observes its delayed register and the
reference combinational next state.

Prioritize the privilege candidate before a full universal write-alignment
proof: extract both mode gates and the reference low-mode write path; prove a
local semantic discrepancy, then construct a legal full execution witness if
possible. If reachability fails, continue the token/operand/privilege invariant
rather than asserting the original44 false. Keep its Admitted until either an
actual proof or an actual counterexample is established.

## Compiled local AST evidence

`MisaPrivilegeLocal.v` now compiles in the home-directory Coq8.20.1 environment
(`/tmp/misa-privilege-local.log`, exit0, closed global context). `dut_actual`
and `reference_actual` prove selected declarations are the actual AST slices.
Both slices are evaluated with `MisaInitialConstants.node_step`, which uses the
model expression evaluator, inferred node type and fit.

Boundary values are explicit: both privilege fields0, addresses0x301, old
misa8, immediate1. DUT incoming wen43314 and reference CSR-presence17309 are
supplied as true. The results prove both mode tests true, DUT write gate43903
false, reference write-permission17251 true, DUT selected next41985=8 and
reference CSRRWI branch17181=1. The reference slice includes actual immediate
extension, address match, all-one masks, write-data combination, presence gate
and write-permission gate, not just a hand-written Boolean abstraction.

This is still a local boundary valuation. It does not prove a full reachable
store, the selected instruction decoder17133, the final reference next-misa
merge, actual valid/reset phase, exception/checker timing, or frontend legal
trace compliance. In particular, do not claim original assertion44 refuted.

## Actual CSRRWI decode and final reference next-misa cone

`MisaPrivilegeNext.v` extends the local experiment to the actual instruction
`0x3010d073` (`CSRRWI x0, misa, 1`). Its boundary contains only register,
input, and memory-read values: commit instruction 8387, commit-valid 8388,
reference MXLEN 9631 = 64, IALIGN 9629 = 32, and old misa 9697 =
`0x8000000000141105`; other boundary values, including current mode and
reset, are zero. No decoder or CSR-branch selector is supplied as a boundary
assumption. The 8,699 actual generated declarations compute the decoder,
all CSR merge branches, and the exception-event cone.

The compiled semantic lemmas establish decoder 17133 = true, valid 9772 =
true, reset 8902 = false, illegal-mode 35574 = true, exception event 9920 =
true, and final next-misa 9848 = 1. The actual final merges through 14663,
14580 and 10205 are included. Thus the computed exception does not undo the
misa update in this local evaluation. `formal_reference_writes_and_traps`
uses `LoFormalExpr.formal_value` with an explicit zero-choice witness and
proves successful evaluation (`Some`); it does not assert that invalid or
symbolic values must universally equal zero.

This remains a local combinational execution from specified boundary
values. No proof connects the boundary register tuple to initialization,
a reachable full-machine history, DUT/ref retirement alignment, or the
assertion-44 sampling cycle. In particular, this is not a proof that assertion
44 is false. A reachable witness still needs privilege transition and CSR
commit history, pipeline/event timing, and compatible memory/input state.

The final versions of `MisaPrivilegeNext.v` and
`MisaPrivilegeNextRegister.v` both passed `coqc` using the `/home/chensj`
proof environment. The former also certifies actual model statement
selection, sorted cone positions, and readiness of every reference from
its supplied boundary or preceding declarations. The latter adds the
actual 16-declaration reset-value construction and statement 54562, the
complete reset mux driving reference register 9697. Its
`register_driver_writes_while_trapping` theorem computes reset false,
exception event true, and register-driver result 1; `tail_all_references_ready`
checks that this tail introduces no missing inputs. This is a local driver
evaluation, not a reachable machine-edge theorem. The semantic theorem's
`Print Assumptions` reports `Closed under the global context`.
