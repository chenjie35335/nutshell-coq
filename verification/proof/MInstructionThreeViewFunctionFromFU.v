From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionRecordedPacketFields ReferenceMInstructionFields ADDThreeViewLocalOperands EXFunctionHistoryRaw EXWBCheckerOrderedHistory CSRResetBubbles WBUControlFields MDUSharedFunction EXFunctionFUHistory.
Module MInstructionThreeViewFunctionFromFU.





Theorem recorded_function_from_fu choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op owner issue:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 ->
 Store.acc 8336%num issue=from_nat 7(MInstructionFamilyDecode.MInstructionFamilyDecode.function op).
Proof.
 move=>Slot At Active InputFU.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 8378%num issue))in Instruction.
 have[_[_ Normalize]]:=ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction view op Active.
 have Match:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.selected_pattern(ReferenceMInstructionFields.ReferenceMInstructionFields.row op)view(ReferenceMInstructionFields.ReferenceMInstructionFields.member op)Active.
 rewrite ReferenceMInstructionFields.ReferenceMInstructionFields.mask_identity ReferenceMInstructionFields.ReferenceMInstructionFields.literal_identity Normalize Instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32)) !(low_low _ (Logic.eq_refl true:32<=64))in Match.
 have Pattern:=ReferenceMInstructionFields.ReferenceMInstructionFields.pattern_from_low_match op _ Match.
 have[Function _]:=MInstructionRecordedPacketFields.MInstructionRecordedPacketFields.recorded_fields choices k states tokens stores History op owner issue At InputFU Pattern.
 exact Function.
Qed.
Theorem actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)op owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2 ->
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7(MInstructionFamilyDecode.MInstructionFamilyDecode.function op).
Proof.
 move=>History EvalMiddle EvalReference Owner Active WBFU.
 have[Valid _]:=ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction reference op Active.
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
 have IssueFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 by rewrite -CapturedFU WBFU.
 have Function:=recorded_function_from_fu choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference op owner issue Checker At Active IssueFU.
 have Observed:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state dut)(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite OriginalAt in Observed. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Observed.
 by rewrite Observed Function.
Qed.
Theorem actual_mdu_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)op owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2 ->
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7(MInstructionFamilyDecode.MInstructionFamilyDecode.function op).
Proof.
 move=>History EvalMiddle EvalReference Owner Active WBFU.
 have Function:=actual_function choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states dut middle reference op owner History EvalMiddle EvalReference Owner Active WBFU.
 by rewrite(MDUSharedFunction.MDUSharedFunction.actual_function dut)Function.
Qed.
Print Assumptions actual_mdu_function.
Print Assumptions recorded_function_from_fu.
Print Assumptions actual_function.
End MInstructionThreeViewFunctionFromFU.
