From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ADDIThreeViewLocalOperands ADDIActualResultAgreement.
Module ADDIThreeViewLocalResult.


Theorem actual_three_view_result choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 64 ->
 is_zero(Store.acc 34651%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 34685%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)).
Proof.
 move=>History EvalMiddle EvalReference Previous Owner Function Active Accept.
 have[Left Right]:=ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner History EvalMiddle EvalReference Previous Owner Function Active Accept.
 exact(ADDIActualResultAgreement.ADDIActualResultAgreement.actual_result choices cycle states tokens stores History previous inputs dut _ _ _ _ reference Function Active Accept Left Right).
Qed.
Print Assumptions actual_three_view_result.
End ADDIThreeViewLocalResult.
