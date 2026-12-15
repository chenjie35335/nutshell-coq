From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTAdd64Cone.
From NutProof Require EXFunctionHistory DUTSRL64Output ReferenceSRLIActualArithmetic.
Module SRLIActualResultAgreement.
(* This is an arithmetic composition lemma. The same-owner operand premises
   must subsequently be obtained from the strict earlier-phase RF induction. *)
Theorem actual_result choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 refphase refprevious refinputs refstates(refview:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 5 ->
 Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30106%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store refview)).
Proof.
 move=>Function Left Right.
 have DUT:=DUTSRL64Output.DUTSRL64Output.selected_output view Function.
 have Ref:=ReferenceSRLIActualArithmetic.ReferenceSRLIActualArithmetic.actual_value refview.
 rewrite DUT Ref Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_result.
End SRLIActualResultAgreement.
