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
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module O:=ADDIThreeViewLocalOperands.ADDIThreeViewLocalOperands.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Theorem actual_resolved_target choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:V.edge_view choices(F.Cycle cycle)previous inputs states)
 (middle:V.edge_view choices(F.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle cycle.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->H.origin_history choices cycle states tokens stores ->
 R.eval_module choices(F.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 R.eval_module choices(F.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(A.lane_store middle))=true ->RF.state_relation(V.view_state middle)) ->
 T.ex_token tokens=Some owner ->Store.acc 7967%num(A.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store reference))=false ->
 Store.acc 41782%num(A.lane_store dut)=
 if is_zero(Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(A.lane_store reference))then
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(A.lane_store dut))(from_nat 3 4))else
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(A.lane_store dut))(Store.acc 23896%num(A.lane_store reference))).
Proof.
 move=>Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have Function:=BranchThreeViewFunction.BranchThreeViewFunction.actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Unit Active.
 have Ordinary:=BranchThreeViewInstruction.BranchThreeViewInstruction.actual_instruction_low2 choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Active.
 have Immediate:=BranchThreeViewImmediate.BranchThreeViewImmediate.actual_immediate choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Owner Unit Active.
 have Taken:=BranchThreeViewFunction.BranchThreeViewFunction.normal_taken_agreement choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner n Bound History EvalMiddle EvalReference Previous Owner Unit Active.
 have ActualTaken:=DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.actual_taken dut n Bound Function.
 have RefTaken:Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(A.lane_store reference)=[::DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(A.lane_store dut))(Store.acc 41618%num(A.lane_store dut))]by rewrite -Taken ActualTaken.
 rewrite(DUTBranchTargetControl.DUTBranchTargetControl.resolved_target dut n Bound Function Ordinary)Immediate RefTaken.
 case:(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate n(Store.acc 41619%num(A.lane_store dut))(Store.acc 41618%num(A.lane_store dut)));reflexivity.
Qed.
Print Assumptions actual_resolved_target.
End BranchThreeViewResolvedTarget.
