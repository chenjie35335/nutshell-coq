From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTAdd64Cone.
From NutProof Require DUTAdd64HistoryOutput ReferenceADDIActualArithmetic.
Module ADDIActualResultAgreement.



(* This is an arithmetic composition lemma. The same-owner operand premises
   must subsequently be obtained from the strict earlier-phase RF induction. *)
Theorem actual_result choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 refphase refprevious refinputs refstates(refview:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 is_zero(Store.acc 34651%num(ActualRegisterLane.ActualRegisterLane.lane_store refview))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store refview))=false ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 34685%num(ActualRegisterLane.ActualRegisterLane.lane_store refview)).
Proof.
 move=>Function Active Accept Left Right.
 have DUT:=DUTAdd64HistoryOutput.DUTAdd64HistoryOutput.actual_output choices k states tokens stores History previous inputs view Function.
 have Ref:=ReferenceADDIActualArithmetic.ReferenceADDIActualArithmetic.actual_sum refview Active Accept.
 rewrite !dut_fit_uint_low. apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!to_Zpos_mod_pow2 DUT Ref Left Right. reflexivity.
Qed.
Print Assumptions actual_result.
End ADDIActualResultAgreement.
