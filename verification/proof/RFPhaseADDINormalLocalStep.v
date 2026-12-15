From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseADDIDirectSelectedStep ADDIThreeViewFunctionFromFU.
Module RFPhaseADDINormalLocalStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.


Theorem normal_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 34651%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Active Accept Reset FU Previous.
 have[owner[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[Slot[Cycle[Past[EXSlot[EvalMiddle[SameBefore Complete]]]]]]]]]]]]]]]]:=RFPhaseADDIDirectSelectedStep.RFPhaseADDIDirectSelectedStep.selected_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Active Accept Reset Previous.
 subst k.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have MidFU:Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=from_nat 3 0.
 { rewrite -SameStore. exact FU. }
 have Function:=ADDIThreeViewFunctionFromFU.ADDIThreeViewFunctionFromFU.actual_function choices cycle t0 slots origin previous a0 a1 s0 i1 s1 ex_view mid_view after owner Past EvalMiddle Evaluate EXSlot Active Accept MidFU.
 exact(Complete Function).
Qed.
Print Assumptions normal_step.
End RFPhaseADDINormalLocalStep.
