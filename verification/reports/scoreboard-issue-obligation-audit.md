# Scoreboard issue obligation: focused source/AST audit

This is a read-only proof-design audit, not a newly proved invariant. No Coq compilation or source changes were performed for this audit. It refines the scoreboard item in `pipeline-ordered-history-gap.md`, without repeating the wider RF/PC/history audit. The report file is the only task artifact.

## Smallest useful contract

Split the requested result into two obligations:

1. **Combinational admission:** for either source, actual ISU out.valid=true and both its EX/WB forwarding selectors=false imply the corresponding current scoreboard bit is false. Actual issue capture implies out.valid, so capture can replace out.valid after a short event-binding proof. This statement needs neither ISA correspondence nor a history invariant.
2. **Reachable-state coverage:** every nonzero-destination writer older than the candidate issue, still live and not yet reflected in the current physical RF, is represented by a busy bit. This is an induction over actual initial state and cycle transitions, not an assumption to add to the final ISA theorem. Combining (1) with coverage excludes an outstanding older writer.

A minimal local strengthening for (2) covers EX valid + raw rfWen and WB valid + effective rfWen at their current destinations. It can be attached to the existing EX/WB token invariant. Separate token residency/order proves that every relevant older writer is in these stages; scoreboard logic alone does not establish retirement ordering or RF/reference equality.

Use the **one-way** coverage implication, not busy iff outstanding writer. ISU sets a destination bit on every issue fire, without qualifying it by rfWen. A nonwriter's stale destination can therefore create conservative busy bits. This does not violate the requested safety implication; it matters to any later liveness claim.

## Actual source behavior

`src/main/scala/nutcore/RF.scala:43–53` and `backend/seq/ISU.scala:41–93` give:

- `EXdep(r) = r!=0 && r==EX.rd && EX.rawWen && EX.valid`.
- `WBdep(r) = r!=0 && r==WB.rd && WB.rfWen`.
- `dontForward = EX.fu!=alu && EX.fu!=lsu`.
- `EXselect = EXdep && !dontForward`.
- `WBselect = WBdep && (dontForward ? !EXdep : true)`.
- `ready(r) = !busy[r] || EXselect || WBselect`; out.valid is input.valid AND both ready bits.
- `set = issueFire ? onehot(issue.rd) : 0`, regardless of issue rfWen.
- `clear = WB.rfWen && !isDepend(WB.rd,EX.rd,EX.rawWen&&EX.valid) ? onehot(WB.rd) : 0`.
- Normal update is `((busy & ~clear) | set)` with bit 0 forcibly cleared. Set wins simultaneous set/clear. ISU flush clears busy; unit reset also clears it.

Thus equal-destination WB and live EX cannot incorrectly clear the EX writer's busy bit. New issue of that destination also wins a simultaneous clear. Conversely, EX selector=false alone does not mean there is no EX dependency: a CSR/MDU writer can be dependent but unforwardable. Such a writer is excluded by admission + coverage, not by selector algebra alone.

EX forwarding advertises **raw** input rfWen (`EXU.scala:123–127`). EX output rfWen (`EXU.scala:90`) additionally suppresses LSU faults/misalignment and CSR wenFix. WB qualifies the captured effective rfWen with WB valid (`WBU.scala:35`). Coverage can safely overapproximate EX with raw rfWen, but requires the real implication effectiveWen -> rawWen; it must not identify them.

## Candidate generated AST binding map

The FIRRTL has 54,199 node declarations and the Coq model has 54,199 Snode declarations. Their ordered alignment was checked, and the selected FIRRTL expressions were compared with the displayed Coq AST references/operators. These are static audit bindings, not Coq membership/equation certificates. Statement numbers below mean `lo_module_0_stmt_N`.

| Meaning | Signal ID | Statement(s) |
|---|---:|---|
| busy UInt32 register | 45968 | declaration 16253; driver 16671 |
| busy reset / clock | 8144 / 8145 | reset alias 56349 binds 8144 <- global reset1297 |
| src1/src2 register indexes | 8099 / 8098 | read by 16254 / 16259 |
| extracted busy[src1]/busy[src2] | 46197 / 46193 | 16255 / 16260 |
| EX valid / rawWen / rd at ISU | 8023 / 8021 / 8019 | aliases 56466–56468 then 21829–21831 to 8009 / 7963 / 7962 |
| qualified EX write enable | 46046 | 16223 |
| dontForward | 46202 | 16224–16226; FU8015 |
| src1/src2 EX dependency | 46207 / 46203 | 16227–16234 |
| src1/src2 WB dependency | 46205 / 46200 | 16235–16242; WB rd8027, wen8029 |
| src1/src2 EX selectors | 46007 / 46006 | 16243–16246 |
| src1/src2 WB selectors | 46181 / 46130 | 16247–16252 |
| src1/src2 ready | 46190 / 46188 | 16254–16263 |
| out.valid expression / port | 46008 / 8379 | 16264–16265; connection16580 |
| issue fire | 46039 | 16477: ready8031 AND valid8379 |
| issue ready alias | 8031 <- 8030 | 56462 |
| issue destination | 8096 | set shift16478; ctrl output8332 alias16627 |
| clear mask | 46032 | 16468–16476 |
| set mask | 46029 | 16477–16480 |
| normal busy update | 46025 | 16487–16491 |
| flush-zero update | 46026 | 16481–16486 |
| flush-select update | 45967 | 16492: flush8013 selects zero/update |
| scoreboard flush | 8013 <- 8012 | 56471; 56237 extracts bit0 of backend flush1072 |

The busy driver is explicitly `mux(reset8144, UInt32(0), node45967)`. It is not an implicit asynchronous reset effect that can be omitted from the transition statement.

## Reuse, with exact limits

- `DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb`: issue capture8324 and EX valid8009 imply WB capture8256. This is the needed replacement/progress fact for the local stage invariant; it does not prove busy coverage.
- `EXPipelineStateTransition.ex_stage_hold_two_views` and `ex_stage_capture_two_views`: actual EX valid/control/operand hold and capture. Reuse the generic valid/control parts; no reason to duplicate payload proofs.
- `EXValidTransition.valid_transition_two_views`, `WBUValidTransition.valid_transition_two_views`: actual reset/flush/capture/consume behavior. WB bubble behavior matters to removing completed writers.
- `DUTIssueControlContract.issue_controls_two_views` plus `DUTIssueControlHold`: capture/hold of raw EX destination and write control. `WBUControlFields.control_fields_two_views`, `observed_dest`, `observed_wen_payload`: EX->WB effective control and destination observations. A valid-gated write-enable binding still needs checking; a payload theorem is not an event theorem.
- `ActualFlatEdgeView.view_nodes` / `view_connections`, `ActualRegisterLane.lane_driver_value` / `lane_current_carry`, and `RFInitializationBase.initial_evaluation_register_zero` provide the generic actual-semantics machinery for busy initialization, transition and carry. New busy declaration/driver/frame certificates are necessary; shared RF lane metadata does not include busy45968.
- `DUTOperandForwardView.left_forward_value_in_view` / `right_forward_value_in_view` prove the existing EX-before-WB operand mux formula. Their frontier premises **assume selector values**, and `DUTOperandSelectors.dut_operand_selector_frontier` also fixes src1/src2 types and indexes x2/x3. They do not derive those flags from destination/dependency/scoreboard signals and are not yet arbitrary-register read contracts.
- `DUTISUADDOperands.isu_add_left_operand` / `isu_add_right_operand` connect that mux to RF x2/x3 under the same frontier. `DUTIssueOperandContract.issue_left_two_views` / `issue_right_two_views` carry actual selected values into EX. These are useful consumers of the new contract, not substitutes for it.
- `DUTALUForwardWriteback.alu_forward_to_next_wb_data` / `alu_forward_to_next_valid_wb` only cover the ALU forwarding case with explicit flush/reset conditions. Do not generalize their data result to LSU/CSR/MDU by naming.

The existing pipeline audit records the compile status of these modules. This task inspected source statements without re-running compilation or independently updating their build provenance. A targeted search for busy45968/readiness46197/46193/46190/46188/fire46039 in non-generated proof files found no existing scoreboard-specific theorem.

## Minimal new proof obligations and induction cases

1. **Admission cone:** certify statements16254–16265 + connection16580, their UInt widths, and real final equations. Derive `out.valid=true && EXselect=false && WBselect=false -> extractedBusyBit=false`, parameterized over the two source lanes. No ISA assumptions and no 32-way register case split are needed here.
2. **Index interpretation:** with actual UInt32 busy and UInt5 source values, connect `bits(dshr(busy,source),0,0)` to `nth false busy (to_nat source)`. Keep width evidence explicit; derive it from actual register/connection widths, not a new final premise. x0 is separate: busy[0]=false and architectural RF read0=0; it has no pending writer obligation.
3. **Busy initialization/transition/carry:** prove the actual 32-bit set/clear/flush/reset formula, then the per-bit lemmas “set wins”, “clear only matching WB without live same-rd EX”, and “other bits preserved”. Prove initial busy=0 with the existing generic initialization theorem and actual declaration/member/frame facts.
4. **Event and payload bindings:** equate issueFire46039 to capture8324 using ready8031=8030 and the actual capture cone; equate issue.rd8096 to captured ctrl8332; bind forward valid/rawWen/rd to EX state and valid-gated WB.rfWen to captured effective controls. These are small actual wire paths, not guessed equalities.
5. **Flush/reset coherence:** ISU scoreboard flush and EX pipeline flush both extract backend flush bit0 (8012 and8381). WB flush8320 extracts bit1. The all-writer coverage induction needs actual backend bit0 -> bit1 (or a proven no-surviving-WB-writer alternative), not arbitrary independent flush inputs. `NutCore.scala:173` selects frontend flush bits3:2; IFU source constructs 1111/0011/0000 or 1111/0000, suggesting the two backend bits coincide in this configuration. This remains an actual generated-cone binding obligation. Also bind busy reset8144 to global1297, and stage resets accordingly.
6. **Coverage induction:** base: initial busy and stage valids are zero. Step: held EX writer retains its bit; outgoing EX writer becoming WB retains it because same-rd current WB clear is inhibited; newly captured issue writes set their bit; old WB completion removes a writer and may clear only its bit; simultaneous clear/set uses set priority; reset/flush remove corresponding live tokens while clearing scoreboard. EffectiveWen -> rawWen handles exception suppression conservatively. Prove this on real successful histories or a joint invariant, rather than accepting coverage as an ISA premise.
7. **Final connection:** with token residency/order established elsewhere, combine admission+coverage to exclude older unfinished writers for an RF-selected source. Only then use the joint RF/reference invariant to identify the selected physical RF value with the correct architectural operand. The one-cycle delayed checker commit means this architectural snapshot is not automatically reference-current.

Priority: implement (1), (3), and (4) as small reusable actual-circuit modules; prove (5) before attempting a blanket coverage step. This audit does not claim those modules or the complete joint RF/PC/pipeline invariant already exist.

## Subsequent validation update

PipelineFlushBindings and PipelineFlushCoherence now pass coqc; pipeline_flush_equal is Closed under the global context and proves actual-view equality of ISU8013, EX8381 and WB8320. See pipeline-flush-coherence-compile-result.json. This discharges the flush-coherence sub-obligation above, not the reset/event bindings or reachable busy coverage induction.
