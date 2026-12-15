From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LUIThreeViewOperands CStackImmediateRecordedRightOperand CStackImmediateReferenceSelection.
From NutProof Require EXRecordedALUOperands ReferenceLUIThreeViewFields ReferenceLUIInstructionFields EXFunctionHistoryRaw EXWBCheckerOrderedHistory CSRResetBubbles MscratchPhaseControl PipelineResetCoherence MscratchWDataBindings MscratchDataTypes.
Module CStackImmediateThreeViewRightOperand.
Import LUIThreeViewOperands.LUIThreeViewOperands.


Theorem actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 64 ->
 is_zero(Store.acc(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc(CStackImmediateReferenceValues.CStackImmediateReferenceValues.immediate_node op)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>History EvalMiddle EvalReference Owner Function Active.
 have[Valid _]:=CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.active_instruction reference op Active.
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices cycle states tokens stores History previous inputs dut owner Owner.
 have RecordedFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History _(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite At in RecordedFunction. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in RecordedFunction.
 have IssueFunction:LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 64 by rewrite -RecordedFunction Function.
 pose middle_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens.
 pose middle_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores.
 pose reference_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_tokens.
 pose reference_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_stores.
 have MiddleHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token reference_tokens=Some owner:=checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[last[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound.
 have ReferenceAt:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(record_before cycle.+1 _ _ owner ltac:(lia))(record_before cycle _ _ owner Earlier). exact At. }
 have RRead:=CStackImmediateRecordedRightOperand.CStackImmediateRecordedRightOperand.selected_immediate choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue ex2 wb2 op ReferenceAt Checker Active IssueFunction.
 by rewrite Right RRead.
Qed.
End CStackImmediateThreeViewRightOperand.
