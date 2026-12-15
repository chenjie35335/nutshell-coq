From NutProof Require IMCExceptionOrdinaryCompressedFU.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionArithmeticFU LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace RFPhaseRVCBitwisePolicy WordAddCausalMixedStep MInstructionCausalMixedStep.
From NutProof Require IMCCompressedWordView FrontendIMCStrictJointRun EXTokenHistoryValidity.
From NutProof Require GeneralCommitObservation WBUInstructionContract ReferenceDUTRVCBitwiseFunction MscratchInstructionFields ReferenceRFBitwiseInstruction ReferenceRFStandardSourceGuards IMNoExceptionSelectedArithmeticWB IMCCArithmeticCapture IMRegisterArithmeticReferenceViews.

Module IMCExceptionOrdinarySelectedCompressedWB.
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
Theorem selected_wb_not_fu3 middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))!=ones 2 ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)<>from_nat 3 3.
Proof.
 move=>Slot Valid Compressed.
 have Origin:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Execution.
 have Trace:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_trace choices inputs initial current records Execution.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores Origin owner Slot.
 have WBWord:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 have RefWord:=GeneralCommitObservation.reference_instruction_two_views_general choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)states middle_inputs middle_states reference_inputs reference_states middle reference.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7920%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)))in RefWord.
 have LowWord:low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=low 32(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)).
 { rewrite RefWord WBWord MscratchInstructionFields.MscratchInstructionFields.checker_expression_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   by rewrite !(low_low _ (leqnn 64)) !(low_low _ (leqnn 32))(low_low _ (erefl true:32<=64)). }
 have Two:=f_equal(low 2)LowWord.
 rewrite !(low_low _ (Logic.eq_refl true:2<=32))in Two.
 have CurrentCompressed:low 2(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))!=ones 2 by rewrite -Two.
 have[EXValid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores Origin)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut).
 rewrite Slot in EXValid. change(true= ~~is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))in EXValid.
 have ValidEX:is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=false.
 { case Zero:(is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))in EXValid;first discriminate. exact Zero. }
 have[ValidIMC _]:=FrontendIMCStrictJointRun.FrontendIMCStrictJointRun.valid_imc_at_point choices _ initial _ Init(proj1 Domain)current records Execution.
 have CurrentC:=IMCCompressedWordView.IMCCompressedWordView.actual_compressed _ (ValidIMC ValidEX)CurrentCompressed.
 have Word:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.owner_word choices inputs initial current records Execution owner issue Slot At.
 rewrite Word IMCCompressedWordView.IMCCompressedWordView.c_fit64 in CurrentC.
 have Normal:=IMCExceptionOrdinaryCompressedFU.IMCExceptionOrdinaryCompressedFU.normal_not_fu3 MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)previous edge_inputs dut owner issue Init Domain Trace Slot At Reset Flush CurrentC.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state dut)(ActualFlatEdgeView.ActualFlatEdgeView.view_root dut)owner Slot.
 rewrite At in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU.
 have Fit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store dut) by rewrite EXFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Fit. exact Normal.
Qed.
End Actual.
End IMCExceptionOrdinarySelectedCompressedWB.
