From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceBranchSelection BranchRecordedOperands ReferenceBranchInstructionFields EXRecordedALUOperands EXFunctionFUHistory ADDIThreeViewLocalOperands RFPhaseDirectReadBridge EXWBCheckerOrderedHistory EXFunctionHistoryRaw.
From NutProof Require Import DUTAdd64Cone DUTAdd64Types DUTAdd64OutputTypes DUTAdd64Connections.
From NutProof Require BranchThreeViewLocalOperands DUTBranchTakenArithmetic ReferenceBranchPredicateArithmetic DUTComparisonViewOutput.
From NutProof Require BranchThreeViewFunction BranchThreeViewInstruction BranchThreeViewImmediate DUTBranchTargetControl.
Module BranchThreeViewResolvedTarget.









Theorem actual_resolved_target choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=
 if is_zero(Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(ActualRegisterLane.ActualRegisterLane.lane_store reference))then
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(from_nat 3 4))else
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))).
Proof.
 move=>Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have Function:=BranchThreeViewFunction.BranchThreeViewFunction.actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Unit Active.
 have Ordinary:=BranchThreeViewInstruction.BranchThreeViewInstruction.actual_instruction_low2 choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Active.
 have Immediate:=BranchThreeViewImmediate.BranchThreeViewImmediate.actual_immediate choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Unit Active.
 have Taken:=BranchThreeViewFunction.BranchThreeViewFunction.normal_taken_agreement choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have ActualTaken:=DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.actual_taken dut n Bound Function.
 have RefTaken:Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(ActualRegisterLane.ActualRegisterLane.lane_store reference)=[::DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))]by rewrite -Taken ActualTaken.
 rewrite(DUTBranchTargetControl.DUTBranchTargetControl.resolved_target dut n Bound Function Ordinary)Immediate RefTaken.
 case:(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)));reflexivity.
Qed.
Print Assumptions actual_resolved_target.
End BranchThreeViewResolvedTarget.
