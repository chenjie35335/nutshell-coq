From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CRegisterJumpRecordedFunctionModes JALRActualResolvedTarget CRegisterJumpThreeViewLocalOperands.
Module CRegisterJumpThreeViewResolvedTarget.










(* Simultaneous RF induction supplies only the pre-existing middle RF IH.
   Captured fault override, call/return function selection, rs1 and Iimm are
   recovered internally from this actual owner and selected reference row. *)
Theorem actual_target choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner op:
 CRegisterControlSourceFields.CRegisterControlSourceFields.register_op op ->EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::NutCoreModel.lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0 ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 39(LoFirrtl.addB_ext(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))(zeros 64)).
Proof.
 move=>Cases History EvalMiddle EvalReference Previous Owner Unit Selected.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Selected.
 have[f Function]:=CRegisterJumpRecordedFunctionModes.CRegisterJumpRecordedFunctionModes.same_owner_ex_function choices cycle states tokens stores previous inputs dut owner op Cases History Owner Pattern Unit.
 have[Left Right]:=CRegisterJumpThreeViewLocalOperands.CRegisterJumpThreeViewLocalOperands.actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference owner op Cases History EvalMiddle EvalReference Previous Owner Unit Selected.
 by rewrite(JALRActualResolvedTarget.JALRActualResolvedTarget.actual_target dut f Function)Left Right.
Qed.
End CRegisterJumpThreeViewResolvedTarget.
Print Assumptions CRegisterJumpThreeViewResolvedTarget.actual_target.
