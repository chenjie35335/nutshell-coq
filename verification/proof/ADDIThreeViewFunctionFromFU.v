From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ADDIRecordedFunctionFromFU ADDThreeViewLocalOperands ReferenceADDIInstructionFields EXFunctionHistoryRaw EXWBCheckerOrderedHistory CSRResetBubbles WBUControlFields.
Module ADDIThreeViewFunctionFromFU.



Theorem actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 34651%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0 ->
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 64.
Proof.
 move=>History EvalMiddle EvalReference Owner Active Accept WBFU.
 have[Valid _]:=ReferenceADDIInstructionFields.ReferenceADDIInstructionFields.active_instruction reference Active Accept.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { case E:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 pose middle_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens.
 pose middle_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)stores.
 pose reference_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_tokens.
 pose reference_stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)middle_stores.
 have MiddleHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 middle_states middle_tokens middle_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle previous inputs states middle_inputs middle_states tokens stores dut middle History EvalMiddle.
 have ReferenceHistory:EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+2 reference_states reference_tokens reference_stores:=EXFunctionHistory.EXFunctionHistory.origin_next choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores middle reference MiddleHistory EvalReference.
 have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token reference_tokens=Some owner:=ADDThreeViewLocalOperands.ADDThreeViewLocalOperands.checker_owner_from_valid choices cycle previous inputs states middle_inputs middle_states reference_inputs reference_states dut middle reference tokens owner Owner Valid.
 have[issue At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory owner Checker.
 have[last[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound.
 have OriginalAt:stores owner=Some issue.
 { have Copy:=At. unfold reference_stores,middle_stores in Copy.
   rewrite(ADDThreeViewLocalOperands.ADDThreeViewLocalOperands.record_before cycle.+1 _ _ owner ltac:(lia))(ADDThreeViewLocalOperands.ADDThreeViewLocalOperands.record_before cycle _ _ owner Earlier)in Copy.
   exact Copy. }
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state dut)(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite OriginalAt in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous inputs states middle_inputs middle_states dut middle Consume.
 rewrite EXFU ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in CapturedFU.
 have IssueFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 by rewrite -CapturedFU WBFU.
 have Function:=ADDIRecordedFunctionFromFU.ADDIRecordedFunctionFromFU.recorded_function_from_fu choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference owner issue Checker At Active Accept IssueFU.
 have Observed:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state dut)(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite OriginalAt in Observed. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Observed.
 by rewrite Observed Function.
Qed.
Print Assumptions actual_function.
End ADDIThreeViewFunctionFromFU.
