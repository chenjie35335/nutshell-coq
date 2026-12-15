From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceBranchSelection BranchRecordedOperands ReferenceBranchInstructionFields EXRecordedALUOperands EXFunctionFUHistory ADDIThreeViewLocalOperands RFPhaseDirectReadBridge EXWBCheckerOrderedHistory EXFunctionHistoryRaw.
From NutProof Require Import DUTAdd64Cone DUTAdd64Types DUTAdd64OutputTypes DUTAdd64Connections.
From NutProof Require BranchThreeViewLocalOperands DUTBranchTakenArithmetic ReferenceBranchPredicateArithmetic DUTComparisonViewOutput.
Module BranchThreeViewTakenAgreement.









Theorem actual_taken_agreement choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 Store.acc 45573%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=
 Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Bound History EvalMiddle EvalReference Previous Owner Unit Active Function.
 have[Left Right]:=BranchThreeViewLocalOperands.BranchThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have DUT:=DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.actual_taken dut n Bound Function.
 have Ref:=ReferenceBranchPredicateArithmetic.ReferenceBranchPredicateArithmetic.actual_taken reference n Bound.
 have LeftType:=DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type dut 41619%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have RightType:=DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type dut 41618%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have LeftConnection:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections dut 41619%num(@Eref VarOrder.T 41415%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have RightConnection:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections dut 41618%num(@Eref VarOrder.T 41413%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have LeftWidth:=add64_connection_width _ _ _ _ _ _ _ _ LeftConnection LeftType.
 have RightWidth:=add64_connection_width _ _ _ _ _ _ _ _ RightConnection RightType.
 have LL:low 64(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)by rewrite -{1}LeftWidth low_size.
 have RR:low 64(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)by rewrite -{1}RightWidth low_size.
 by rewrite DUT Ref -Left -Right LL RR.
Qed.
Print Assumptions actual_taken_agreement.
End BranchThreeViewTakenAgreement.
