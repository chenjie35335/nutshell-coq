From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require MInstructionSelectedWritebackDirectBefore DIVThreeViewActualResult RFPhaseMInstructionWritebackLocalStep.
Module RFPhaseDIVNormalLocalStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.






Theorem normal_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.exceptional_pair(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store after))(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Active Reset FU Compatible Previous.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have CurrentHistory:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[Valid _]:=ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction after MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV Active.
 have[_[_ Slots]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k.+1 s1 _ _ CurrentHistory)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 have Owner:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner.
 { case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))=>[owner|];first by exists owner.
   rewrite Slot /EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in Slots. discriminate Slots. }
 destruct Owner as[owner Slot].
 have[issue[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[At[Past[PastAt[EXSlot[MidHistory[WBSlot[EXFU[RD[Write Data]]]]]]]]]]]]]]]]]]]]]]:=MInstructionSelectedWritebackDirectBefore.MInstructionSelectedWritebackDirectBefore.same_owner_selected_direct_before choices k older i0 s0 i1 s1 tokens stores History before after MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV owner Evaluate Slot Active FU.
 subst k.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have PreviousMiddle:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state mid_view).
 { move=>Clear. rewrite -SameBefore. apply Previous. by rewrite SameStore. }
 have MidFU:Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=from_nat 3 2 by rewrite -SameStore.
 have Result:=DIVThreeViewActualResult.DIVThreeViewActualResult.actual_result choices cycle t0 slots origin previous a0 a1 s0 i1 s1 ex_view mid_view after owner Past EvalMiddle Evaluate PreviousMiddle EXSlot Active MidFU Compatible.
 have ActualData:Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.data MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV)(ActualRegisterLane.ActualRegisterLane.lane_store after))by rewrite Data Result.
 exact(RFPhaseMInstructionWritebackLocalStep.RFPhaseMInstructionWritebackLocalStep.instruction_step choices cycle.+1 older i0 s0 i1 s1 tokens stores events before after MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV owner Ledger Evaluate Slot Active Reset Previous Write RD ActualData).
Qed.
Print Assumptions normal_step.
End RFPhaseDIVNormalLocalStep.
