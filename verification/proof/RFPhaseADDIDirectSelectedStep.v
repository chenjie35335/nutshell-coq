From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require ADDISelectedWritebackDirectBefore ADDIThreeViewLocalResult RFPhaseADDIWritebackLocalStep ReferenceADDIDestination ReferenceADDIInstructionFields.
Module RFPhaseADDIDirectSelectedStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.



Theorem selected_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 34651%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 exists owner cycle previous a0 t0 a1 slots origin
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous a0 t0)
 (mid_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)t0 a1 s0),
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\ k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle t0 slots origin /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token slots=Some owner /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]t0 a1 false=Some s0 /\
 ActualFlatEdgeView.ActualFlatEdgeView.view_state before=ActualFlatEdgeView.ActualFlatEdgeView.view_state mid_view /\
 (Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 7 64 ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)).
Proof.
 move=>Evaluate Active Accept Reset Previous.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have CurrentHistory:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[Valid _]:=ReferenceADDIInstructionFields.ReferenceADDIInstructionFields.active_instruction after Active Accept.
 have[_[_ Slots]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k.+1 s1 _ _ CurrentHistory)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 have Owner:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner.
 { case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))=>[owner|];first by exists owner.
   rewrite Slot /EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in Slots. discriminate Slots. }
 destruct Owner as[owner Slot].
 have[issue[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[At[Past[PastAt[EXSlot[MidHistory[WBSlot Controls]]]]]]]]]]]]]]]]]]]:=
 ADDISelectedWritebackDirectBefore.ADDISelectedWritebackDirectBefore.same_owner_selected_addi_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot Active Accept.
 subst k.
 exists owner,cycle,previous,a0,t0,a1,slots,origin,ex_view,mid_view.
 apply(conj Slot). apply(conj Logic.eq_refl). apply(conj Past). apply(conj EXSlot). apply(conj EvalMiddle). apply(conj SameBefore).
 move=>Function.
 have[FU[RD[Write Data]]]:=Controls Function.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have PreviousMiddle:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state mid_view).
 { move=>Clear. rewrite -SameBefore. apply Previous. by rewrite SameStore. }
 have Result:=ADDIThreeViewLocalResult.ADDIThreeViewLocalResult.actual_three_view_result choices cycle t0 slots origin previous a0 a1 s0 i1 s1 ex_view mid_view after owner Past EvalMiddle Evaluate PreviousMiddle EXSlot Function Active Accept.
 have ActualData:Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 34685%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) by rewrite Data Result.
 have ReferenceRD:=ReferenceADDIDestination.ReferenceADDIDestination.actual_field after Active Accept.
 have ActualRD:Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after) by rewrite RD ReferenceRD.
 exact(RFPhaseADDIWritebackLocalStep.RFPhaseADDIWritebackLocalStep.add_step choices cycle.+1 older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Active Accept Reset Previous Write ActualRD ActualData).
Qed.
Print Assumptions selected_step.
End RFPhaseADDIDirectSelectedStep.
