From NutProof Require IMCExceptionOrdinaryRVCBitwiseFU.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionArithmeticFU LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace RFPhaseRVCBitwisePolicy WordAddCausalMixedStep MInstructionCausalMixedStep.
From NutProof Require GeneralCommitObservation WBUInstructionContract ReferenceDUTRVCBitwiseFunction MscratchInstructionFields ReferenceRFBitwiseInstruction ReferenceRFStandardSourceGuards IMNoExceptionSelectedArithmeticWB IMCRVCBitwiseCapture IMRegisterArithmeticReferenceViews.

Module IMCExceptionOrdinarySelectedRVCBitwiseWB.
Lemma selected_policy (k:nat) before after op:
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported op=true ->is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op)after)=false ->Store.acc 7879%num before=from_nat 3 0 ->RFPhaseRVCBitwisePolicy.RFPhaseRVCBitwisePolicy.rvc_event before after.
Proof. move=>Supported Selected Normal. exists op. exact(conj Supported(conj Selected Normal)). Qed.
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
Theorem selected_wb_fu middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported op=true ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)=from_nat 3 0.
Proof.
 move=>Ordinary Slot Selected.
 have Origin:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Execution.
 have Trace:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_trace choices inputs initial current records Execution.
 have[Valid _]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction op reference Selected.
 have[Reset[Flush Consume]]:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores Origin owner Slot.
 have Pattern:=ReferenceDUTRVCBitwiseFunction.ReferenceDUTRVCBitwiseFunction.reference_pattern reference op Ordinary Selected.
 have WBWord:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 have RefWord:=GeneralCommitObservation.reference_instruction_two_views_general choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)states middle_inputs middle_states reference_inputs reference_states middle reference.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7920%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)))in RefWord.
 have LowWord:low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=low 32(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)).
 { rewrite RefWord WBWord MscratchInstructionFields.MscratchInstructionFields.checker_expression_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   by rewrite !(low_low _ (leqnn 64)) !(low_low _ (leqnn 32))(low_low _ (erefl true:32<=64)). }
 rewrite LowWord in Pattern.
 change(IMCRVCBitwiseCapture.IMCRVCBitwiseCapture.pattern op(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)))in Pattern.
 have Word:=@IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.owner_word choices inputs initial current records Execution owner issue Slot At.
 rewrite Word in Pattern. apply(proj1(IMCRVCBitwiseCapture.IMCRVCBitwiseCapture.pattern_fit op _))in Pattern.
 have Normal:=IMCExceptionOrdinaryRVCBitwiseFU.IMCExceptionOrdinaryRVCBitwiseFU.normal_fu MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)previous edge_inputs dut owner issue Init Domain Trace Slot At Reset Flush op Ordinary Pattern.
 have[Captured _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 rewrite Captured Normal. reflexivity.
Qed.
Theorem selected_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported op=true ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->RFPhaseRVCBitwisePolicy.RFPhaseRVCBitwisePolicy.rvc_event(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Ordinary Slot Selected.
 exact(selected_policy k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference)op Ordinary Selected(selected_wb_fu middle_inputs middle_states reference_inputs reference_states middle reference owner op Ordinary Slot Selected)).
Qed.
Theorem selected_inherited_allowed middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner op:
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported op=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Supported Slot Active. do 8 left. right.
 exact(selected_allowed middle_inputs middle_states reference_inputs reference_states middle reference owner op Supported Slot Active).
Qed.
End Actual.
Print Assumptions selected_policy.
Print Assumptions selected_wb_fu.
Print Assumptions selected_allowed.
Print Assumptions selected_inherited_allowed.
End IMCExceptionOrdinarySelectedRVCBitwiseWB.
