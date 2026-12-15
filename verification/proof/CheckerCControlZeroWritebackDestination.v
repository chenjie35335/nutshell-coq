From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseWritebackDestination.
From NutProof Require CheckerPastWritebackDirectBefore WBIssueStoreOrigin.
From NutProof Require CheckerCControlZeroPacket.
Module CheckerCControlZeroWritebackDestination.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_zero choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op:
 op<>CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=zeros 5.
Proof.
 move=>NoLink Evaluate Slot Active.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have CurrentHistory:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[issue_store[At RDValue]]:=CheckerCControlZeroPacket.CheckerCControlZeroPacket.same_owner_zero_destination choices k.+1 s1 _ _ CurrentHistory s0 i1 after owner op NoLink Slot Active.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB Data]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot.
 have[before_issue BeforeAt]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner CurrentWB.
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have CurrentAt:EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some before_issue.
 { rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner BoundWB CurrentWB). exact BeforeAt. }
 change(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue_store)in At.
 rewrite At in CurrentAt. injection CurrentAt as Equal. subst before_issue.
 have PastAt:origin owner=Some issue_store by rewrite -Preserve.
 subst k.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 have CaptureActive:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have[_[WBTarget _]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view CaptureActive.
 rewrite EXRD RDValue in WBTarget.
 rewrite SameStore WBTarget. reflexivity.
Qed.
End CheckerCControlZeroWritebackDestination.
