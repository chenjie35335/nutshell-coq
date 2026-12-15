From NutProof Require IMCExceptionOrdinaryArithmeticFU.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace WordAddCausalMixedStep MInstructionCausalMixedStep.
Module IMCExceptionOrdinarySelectedArithmeticWB.
Section Actual.
Context choices inputs initial current records
 (Execution:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true).
Let dut:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Let tokens:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current.
Let stores:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current.
Let states:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current.
Let previous:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current.
Let edge_inputs:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current.
Lemma actual_trace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current).
Proof.
 exact(EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states dut tokens stores(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution)).
Qed.
Lemma actual_origin:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ actual_trace.
 exact(EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline).
Qed.
Lemma owner_word owner issue:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8378%num issue).
Proof.
 move=>Slot At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores actual_origin.
 have[EX _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words(ActualFlatEdgeView.ActualFlatEdgeView.view_state dut)(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut).
 have Word:=EX owner Slot. rewrite(Projection owner)At in Word. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Word. exact Word.
Qed.
Lemma selected_gates middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states):
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=true /\
 is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=true /\
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
Proof.
 move=>Valid.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Gates:is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)) &&
 (is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))=true.
 { case Test:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)) &&
 (is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)) && ~~is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))));first reflexivity.
 rewrite Test in Formula. rewrite Formula in Valid. discriminate Valid. }
 move/andP:Gates=>[_ Rest]. move/andP:Rest=>[Both Consume]. move/andP:Both=>[Reset Flush].
 have[FlushEqual _]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width dut.
 split;first by rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal dut).
 split;first by rewrite FlushEqual.
 exact(negbTE Consume).
Qed.

Theorem m_selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 2.
Proof.
 move=>Slot Selected.
 have[Valid _]:=ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction reference op Selected.
 have[Reset[Flush Consume]]:=selected_gates middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores actual_origin owner Slot.

 have Pattern:=ReferenceMInstructionThreeViews.ReferenceMInstructionThreeViews.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Selected.
 rewrite(owner_word owner issue Slot At)in Pattern. apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 have Normal:=IMCExceptionOrdinaryArithmeticFU.IMCExceptionOrdinaryArithmeticFU.m_normal_fu MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)previous edge_inputs dut owner issue Init Domain actual_trace Slot At Reset Flush op Pattern.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Normal. reflexivity.
Qed.
Theorem word_add_selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(WordAddCaptureCausality.WordAddCaptureCausality.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0.
Proof.
 move=>Slot Selected.
 have[Valid _]:=WordAddCaptureCausality.WordAddCaptureCausality.active_fields reference op Selected.
 have[Reset[Flush Consume]]:=selected_gates middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores actual_origin owner Slot.

 have Pattern:=WordAddCaptureCausality.WordAddCaptureCausality.selected_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference op Selected.
 rewrite(owner_word owner issue Slot At)in Pattern. apply(proj1(WordAddCaptureCausality.WordAddCaptureCausality.pattern_fit op _))in Pattern.
 have Normal:=IMCExceptionOrdinaryArithmeticFU.IMCExceptionOrdinaryArithmeticFU.word_add_normal_fu MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)previous edge_inputs dut owner issue Init Domain actual_trace Slot At Reset Flush op Pattern.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Normal. reflexivity.
Qed.
Theorem word_add_selected_policy middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(WordAddCaptureCausality.WordAddCaptureCausality.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Slot Selected.
 have Normal:=word_add_selected_wb_fu middle_inputs middle_states reference_inputs reference_states middle reference owner op Slot Selected.
 do 17 left.
 exact(WordAddCausalMixedStep.WordAddCausalMixedStep.selected_normal_included k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference)op Selected Normal).
Qed.
End Actual.
End IMCExceptionOrdinarySelectedArithmeticWB.
