From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CBThreeViewPayloads CBThreeViewLocalOperands DUTCBranchTargetControl ReferenceCBDecision.
Module CBThreeViewResolvedTarget.
















Theorem actual_target choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner op:
 DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.branch_op op ->EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc(IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=
 if ReferenceCBDecision.ReferenceCBDecision.taken(CBRecordedOperands.CBRecordedOperands.refop op)(ReferenceCBDecision.ReferenceCBDecision.register_value reference)then
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)))else
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(from_nat 2 2)).
Proof.
 move=>Cases History EvalMiddle EvalReference Previous Slot Unit Active.
 have Function:=CBThreeViewPayloads.CBThreeViewPayloads.actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner op Cases History Slot Unit Active.
 have Ordinary:=CBThreeViewPayloads.CBThreeViewPayloads.actual_instruction_low2 choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner op Cases History Slot Unit Active.
 have Immediate:=CBThreeViewPayloads.CBThreeViewPayloads.actual_immediate choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner op Cases History Slot Unit Active.
 have[Left Right]:=CBThreeViewLocalOperands.CBThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner op Cases History EvalMiddle EvalReference Previous Slot Unit Active.
 have RefActive:is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard(CBRecordedOperands.CBRecordedOperands.refop op))(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false.
 { destruct Cases as[Case|Case];subst op;exact Active. }
 have Operand:=ReferenceCBPrimeSource.ReferenceCBPrimeSource.actual_operand reference(CBRecordedOperands.CBRecordedOperands.refop op)RefActive.
 have Width:size(ReferenceCBDecision.ReferenceCBDecision.register_value reference)=64 by rewrite /ReferenceCBDecision.ReferenceCBDecision.register_value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have EQ:(ReferenceCBDecision.ReferenceCBDecision.register_value reference==zeros 64)=is_zero(ReferenceCBDecision.ReferenceCBDecision.register_value reference).
 { have Zero:=is_zero_eq_zeros(ReferenceCBDecision.ReferenceCBDecision.register_value reference). rewrite Width in Zero. symmetry. exact Zero. }
 have Taken:DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate(DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.index op)(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=ReferenceCBDecision.ReferenceCBDecision.taken(CBRecordedOperands.CBRecordedOperands.refop op)(ReferenceCBDecision.ReferenceCBDecision.register_value reference).
 { rewrite Left Right Operand. change(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.predicate(DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.index op)(ReferenceCBDecision.ReferenceCBDecision.register_value reference)(zeros 64)=ReferenceCBDecision.ReferenceCBDecision.taken(CBRecordedOperands.CBRecordedOperands.refop op)(ReferenceCBDecision.ReferenceCBDecision.register_value reference)).
 destruct Cases as[Case|Case];subst op.
 - change((ReferenceCBDecision.ReferenceCBDecision.register_value reference==zeros 64)=is_zero(ReferenceCBDecision.ReferenceCBDecision.register_value reference)). exact EQ.
 - change(~~(ReferenceCBDecision.ReferenceCBDecision.register_value reference==zeros 64)= ~~is_zero(ReferenceCBDecision.ReferenceCBDecision.register_value reference)). by rewrite EQ. }
 have Bound:DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.index op<6 by destruct Cases as[Case|Case];subst op;reflexivity.
 by rewrite(DUTCBranchTargetControl.DUTCBranchTargetControl.resolved_target dut(DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.index op)Bound Function Ordinary)Immediate Taken.
Qed.
Print Assumptions actual_target.
End CBThreeViewResolvedTarget.
