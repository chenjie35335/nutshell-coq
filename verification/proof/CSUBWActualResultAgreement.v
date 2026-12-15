From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTAdd64Cone DUTOperandRegisterView.
From NutProof Require EXFunctionHistory DUTSUBWOutput ReferenceCSUBWActualArithmetic SUBWArithmeticFacts.
Module CSUBWActualResultAgreement.
(* This is an arithmetic composition lemma. The same-owner operand premises
   must subsequently be obtained from the strict earlier-phase RF induction. *)
Theorem actual_result choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 refphase refprevious refinputs refstates(refview:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 40 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 23626%num(ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 23591%num(ActualRegisterLane.ActualRegisterLane.lane_store refview) ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23580%num(ActualRegisterLane.ActualRegisterLane.lane_store refview)).
Proof.
 move=>Function Left Right.
 have DUT:=DUTSUBWOutput.DUTSUBWOutput.selected_output view Function.
 have Ref:=ReferenceCSUBWActualArithmetic.ReferenceCSUBWActualArithmetic.actual_value refview.
 have Width:size(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41618_from_register choices(LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite DUT(SUBWArithmeticFacts.SUBWArithmeticFacts.dut_result _ _ Width)Ref Left Right. reflexivity.
Qed.
Print Assumptions actual_result.
End CSUBWActualResultAgreement.
