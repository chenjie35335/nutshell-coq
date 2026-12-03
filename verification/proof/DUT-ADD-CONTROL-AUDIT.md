# DUT ADD controls: source and exact AST obligations

No DUT, reference model, or instruction scope was changed. These are local and same-view control proofs; they do not establish a frontend-to-retirement instruction trace.

Decoder1 (`frontend/IDU.scala:36–41`) masks the lookup result to DecodeDefault when an interrupt, instruction page fault, or instruction access fault is present. Therefore ADD encoding alone is insufficient. The actual four frontiers of the 904-node cone are: instruction48390 (UInt64) = 0x003100b3, interrupt vector48349 (UInt12) = 0, instruction page-fault48372 = false, and instruction access-fault48497 = false. The resulting actual source nodes are fuOp49908 = 64/UInt7, fuType49909 = 0/UInt3, destination49904 = 1/UInt5, and rfWen49905 = true/UInt1. The cone includes the final BRU call/return override; it does not stop at the initial lookup.

The decoder outputs connect respectively to wires48462,48463,48458,48459. These enter the dataBuffer queue and ISU. The EXU fields required by `ADDControlledWriteback.v` are **current register** values, not current decoder outputs:

| End field | Current register | Captured ISU source | Driver |
| --- | --- | --- | --- |
| ALU func41617 | 7594, UInt7 | 8336 | stmt56766 / node7593 |
| EXU fuType7967 | 7596, UInt3 | 8337 | stmt56765 / node7595 |
| EXU rfDest7962 | 7586, UInt5 | 8332 | stmt56770 / node7585 |

These register drivers are muxes on capture8324. Proving these values from an instruction therefore needs queue selection/data preservation and an issue-to-EXU cycle contract. Directly connecting a contemporaneous instruction value to the EXU current fields would be unsound. WBU capture8256 is a distinct conjunction of8318 and7952, not an unconditional consequence of ADD encoding.

EXU `backend/seq/EXU.scala:90` computes rfWen with LSU and CSR exception suppression. Its actual22-node cone has frontiers7951(flush),7963(input rfWen),7967(fuType),8009(input valid),41523(store misalignment),41526(load misalignment),41787(CSR wenFix),41798(data TLB fault). For input rfWen=true and fuType=ALU0, the checked finite Boolean certificate proves maskedwen41698=true for **all** Boolean values of the other six fields. It does not assume LSU faults/misalignment or CSR wenFix are false. These masks are irrelevant because the LSU/CSR fuValid selectors are false for ALU.

`DUTAddDecoderFlow.v` and `DUTAddWenFlow.v` reuse the generic ValueFlowCertificates checker. It refuses unknown dependencies and evaluates original AST expressions with original type/fit semantics; no unspecified reference is filled with zero. Both modules compiled successfully, each with two Closed assumption audits. `DUTAddControlTypes.v` proves the relevant declared wire/register types in one actual edge view using checked per-chunk no-Snode-overwrite certificates and generic settle type preservation; three audits Closed.

The remaining obligations are architectural/history obligations: derive the four decoder conditions from the actually selected input instruction; connect decoder/queue/ISU/EXU cycles without mixing independent views; and derive capture/flush/reset conditions of the writeback contract. No internal control is assumed to hold unconditionally.

`DUTAddControlView.v` transports both checked value-flow results to the very same actual edge view. Its four assumption audits are Closed. The frontier value callbacks are explicit; wire types are obtained from `DUTAddControlTypes`, not supplied as new hypotheses.

EXU capture uses node8324 = 8379 AND 8030 (statement55995), distinct from WBU capture8256. The additional input rfWen register is7588 (UInt1), capturing ISU8333 through node7587/driver56769. `DUTIssueControlBindings.v` certifies all four actual register declarations, drivers, absence of subsequent register drives, and pending-store frame from global static disjointness. `DUTIssueControlTypes.v` provides the exact source/register/output types in a supplied actual edge view; all three type audits are Closed.

`DUTIssueControlContract.issue_controls_two_views` is now compiled and its assumption audit is Closed. For two explicitly linked actual edge views and before8324 nonzero, it proves:

* after41617 = fitUInt7(before8336);
* after7967 = fitUInt3(before8337);
* after7962 = fitUInt5(before8332);
* after7963 = fitUInt1(before8333).

The proof projects the complete real register driver pass, reset/fit pass, next-cycle initializer, and settled-store frame through `ActualRegisterLane`; it does not posit a register transition equation. The before ISU source values remain explicit. The dataBuffer queue/ISU correspondence is the precise gap between the closed decoder result and these closed EXU capture results.
