From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseADDZeroLocalStep RFPhaseADDNormalLocalStep.
Module RFPhaseADDSupportedLocalStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.


Theorem supported_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 33834%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 (Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 \/Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5 0) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Active Reset[Normal|Zero]Previous.
 - exact(RFPhaseADDNormalLocalStep.RFPhaseADDNormalLocalStep.normal_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Active Reset Normal Previous).
 - exact(RFPhaseADDZeroLocalStep.RFPhaseADDZeroLocalStep.zero_step choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Active Reset Zero Previous).
Qed.
Print Assumptions supported_step.
End RFPhaseADDSupportedLocalStep.
