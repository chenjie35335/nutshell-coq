From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MDUInputPorts RFPhaseDirectReadBridge MInstructionRecordedPacketFields ReferenceMInstructionFields ADDThreeViewLocalOperands EXFunctionHistoryRaw EXWBCheckerOrderedHistory CSRResetBubbles WBUControlFields MDUSharedFunction EXFunctionFUHistory.
Module MThreeViewLocalOperands.




Theorem reference_fields_from_fu choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op owner issue:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 ->
 Store.acc 8103%num issue=[::false] /\ Store.acc 8102%num issue=[::false] /\
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8099%num issue /\
 Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8098%num issue.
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
 have[Function[Kind1[Kind2[Index1 Index2]]]]:=MInstructionRecordedPacketFields.MInstructionRecordedPacketFields.recorded_fields choices k states tokens stores History op owner issue At InputFU Pattern.
 have LI:=ReferenceMInstructionFields.ReferenceMInstructionFields.source_field view op false Active.
 have RI:=ReferenceMInstructionFields.ReferenceMInstructionFields.source_field view op true Active.
 change(Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in LI.
 change(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in RI.
 rewrite Normalize Instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32)) !(low_low _ (Logic.eq_refl true:32<=64))
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 19 15 32 _ Logic.eq_refl)in LI.
 rewrite Normalize Instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32)) !(low_low _ (Logic.eq_refl true:32<=64))
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 24 20 32 _ Logic.eq_refl)in RI.
 exact(conj Kind1(conj Kind2(conj(Logic.eq_trans LI(Logic.eq_sym Index1))(Logic.eq_trans RI(Logic.eq_sym Index2))))).
Qed.
Theorem actual_three_view_operands choices cycle states tokens stores previous inputs middle_inputs middle_states reference_inputs reference_states
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)middle_states reference_inputs reference_states)op owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2 ->
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store reference) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>History EvalMiddle EvalReference Previous Owner Active WBFU.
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
 have[issue[ex1[wb1[ex2[wb2[OriginalAt[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices cycle states tokens stores History previous inputs dut owner Owner.
 have[last[_[Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle states tokens stores History).
 have Earlier:Nat.lt owner cycle by rewrite Owner /EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound.
 have At:reference_stores owner=Some issue.
 { unfold reference_stores,middle_stores. rewrite(ADDThreeViewLocalOperands.ADDThreeViewLocalOperands.record_before cycle.+1 _ _ owner ltac:(lia))(ADDThreeViewLocalOperands.ADDThreeViewLocalOperands.record_before cycle _ _ owner Earlier). exact OriginalAt. }
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state dut)(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Owner.
 rewrite OriginalAt in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous inputs states middle_inputs middle_states dut middle Consume.
 rewrite EXFU ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in CapturedFU.
 have IssueFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 by rewrite -CapturedFU WBFU.
 have[Kind1[Kind2[LI RI]]]:=reference_fields_from_fu choices cycle.+2 reference_states reference_tokens reference_stores ReferenceHistory reference op owner issue Checker At Active IssueFU.
 have[ledger_state[ledger_events[LedgerRoot[Ledger Rest]]]]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.same_issue_reference_ledger choices cycle.+1 middle_states middle_tokens middle_stores MiddleHistory.
 have[LRead RRead]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.selected_reads_from_before choices cycle.+1 states middle_inputs middle_states reference_inputs reference_states middle_tokens middle_stores ledger_events Ledger middle reference owner issue ex1 wb1 ex2 wb2 EvalReference Checker At Flags Kind1 Kind2 LI RI Previous.
 split;[by rewrite Left|by rewrite Right].
Qed.
Print Assumptions reference_fields_from_fu.
Print Assumptions actual_three_view_operands.
End MThreeViewLocalOperands.
