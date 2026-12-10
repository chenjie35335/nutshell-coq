From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require SLTIUThreeViewLocalOperands ImmediateComparisonExactResultAgreement.
Module SLTIUThreeViewLocalResult.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Theorem actual_three_view_result choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(A.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 41617%num(A.lane_store dut)=from_nat 7 3 ->
 is_zero(Store.acc 34500%num(A.lane_store reference))=false ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(A.lane_store dut))=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 34567%num(A.lane_store reference)).
Proof.
 move=>History EvalMiddle EvalReference Previous Owner Function Active.
 have[Left Right]:=SLTIUThreeViewLocalOperands.SLTIUThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner History EvalMiddle EvalReference Previous Owner Function Active.
 have Result:=ImmediateComparisonExactResultAgreement.ImmediateComparisonExactResultAgreement.unsigned_result dut reference Function Left Right.
 by rewrite Result.
Qed.
Print Assumptions actual_three_view_result.
End SLTIUThreeViewLocalResult.
