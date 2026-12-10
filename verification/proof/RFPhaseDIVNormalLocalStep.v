From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require MInstructionSelectedWritebackDirectBefore DIVThreeViewActualResult RFPhaseMInstructionWritebackLocalStep.
Module RFPhaseDIVNormalLocalStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Module R:=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module D:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Theorem normal_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(F.guard D.OpDIV)(L.lane_store after))=false ->
 is_zero(Store.acc 1297%num(L.lane_store after))=true ->
 Store.acc 7879%num(L.lane_store before)=from_nat 3 2 ->
 R.exceptional_pair(Store.acc 20102%num(L.lane_store after))(Store.acc 22466%num(L.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(L.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state after).
Proof.
 move=>Evaluate Active Reset FU Compatible Previous.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have CurrentHistory:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[Valid _]:=F.active_instruction after D.OpDIV Active.
 have[_[_ Slots]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k.+1 s1 _ _ CurrentHistory)_(V.view_root after).
 have Owner:exists owner,T.checker_token(T.advance_tokens k(L.lane_store before)tokens)=Some owner.
 { case Slot:(T.checker_token(T.advance_tokens k(L.lane_store before)tokens))=>[owner|];first by exists owner.
   rewrite Slot /T.occupied /T.active Valid in Slots. discriminate Slots. }
 destruct Owner as[owner Slot].
 have[issue[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[At[Past[PastAt[EXSlot[MidHistory[WBSlot[EXFU[RD[Write Data]]]]]]]]]]]]]]]]]]]]]]:=MInstructionSelectedWritebackDirectBefore.MInstructionSelectedWritebackDirectBefore.same_owner_selected_direct_before choices k older i0 s0 i1 s1 tokens stores History before after D.OpDIV owner Evaluate Slot Active FU.
 subst k.
 have SameStore:L.lane_store before=L.lane_store mid_view by unfold L.lane_store;rewrite SameBefore.
 have PreviousMiddle:is_zero(Store.acc 1297%num(L.lane_store mid_view))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state mid_view).
 { move=>Clear. rewrite -SameBefore. apply Previous. by rewrite SameStore. }
 have MidFU:Store.acc 7879%num(L.lane_store mid_view)=from_nat 3 2 by rewrite -SameStore.
 have Result:=DIVThreeViewActualResult.DIVThreeViewActualResult.actual_result choices cycle t0 slots origin previous a0 a1 s0 i1 s1 ex_view mid_view after owner Past EvalMiddle Evaluate PreviousMiddle EXSlot Active MidFU Compatible.
 have ActualData:Store.acc 8025%num(L.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(F.data D.OpDIV)(L.lane_store after))by rewrite Data Result.
 exact(RFPhaseMInstructionWritebackLocalStep.RFPhaseMInstructionWritebackLocalStep.instruction_step choices cycle.+1 older i0 s0 i1 s1 tokens stores events before after D.OpDIV owner Ledger Evaluate Slot Active Reset Previous Write RD ActualData).
Qed.
Print Assumptions normal_step.
End RFPhaseDIVNormalLocalStep.
