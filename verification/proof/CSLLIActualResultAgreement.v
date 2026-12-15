From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTAdd64Cone.
From NutProof Require EXFunctionHistory DUTSLL64Output ReferenceCSLLIActualArithmetic.
Module CSLLIActualResultAgreement.



(* This is an arithmetic composition lemma. The same-owner operand premises
   must subsequently be obtained from the strict earlier-phase RF induction. *)
Theorem actual_result choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 refphase refprevious refinputs refstates(refview:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 1 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 23898%num(ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 low 6(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 6(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store refview)) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 26247%num(ActualRegisterLane.ActualRegisterLane.lane_store refview)).
Proof.
 move=>Function Left Right.
 have DUT:=DUTSLL64Output.DUTSLL64Output.selected_output view Function.
 have Ref:=ReferenceCSLLIActualArithmetic.ReferenceCSLLIActualArithmetic.actual_value refview.
 rewrite DUT Ref Left !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 unfold ReferenceCSLLIActualArithmetic.ReferenceCSLLIActualArithmetic.calculate,ReferenceSLLActualArithmetic.ReferenceSLLActualArithmetic.calculate.
 by rewrite Right.
Qed.
Print Assumptions actual_result.
End CSLLIActualResultAgreement.
