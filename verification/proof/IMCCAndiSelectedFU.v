From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceRFEventReads ReferenceCAndiInstruction CheckerPastWritebackDirectBefore WBIssueStoreOrigin CheckerBitwiseWritebackDestination WBUControlFields EXFunctionFUHistory EXFunctionHistoryRaw EXWBCheckerOrderedHistory CheckerBitwiseControlPacket.
Module IMCCAndiSelectedFU.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem selected_fu choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists source,Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=if is_zero(Store.acc 50659%num source)then from_nat 3 0 else from_nat 3 3.
Proof.
 move=>Evaluate Slot Active.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have CurrentHistory:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[issue[enqueue[source[At[Earlier[Capture[Instruction[RD[WEN[Function FU]]]]]]]]]]:=ReferenceCAndiInstruction.ReferenceCAndiInstruction.same_owner_destination choices k.+1 s1 _ _ CurrentHistory after owner Slot Active.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB Data]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot.
 have[before_issue BeforeAt]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner CurrentWB.
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have CurrentAt:EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some before_issue.
 { rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner BoundWB CurrentWB). exact BeforeAt. }
 change(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue)in At.
 rewrite At in CurrentAt. injection CurrentAt as Equal. subst before_issue.
 have PastAt:origin owner=Some issue by rewrite -Preserve.
 subst k.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have CaptureActive:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have[FuCaptured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view CaptureActive.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU.
 rewrite FU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu in EXFU.
 exists source. by rewrite SameStore FuCaptured EXFU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu.
Qed.
End IMCCAndiSelectedFU.
