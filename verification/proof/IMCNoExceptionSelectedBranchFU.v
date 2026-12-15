From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionArithmeticFU LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace WordAddCausalMixedStep MInstructionCausalMixedStep.
From NutProof Require DUTBranchSelectedOperands ReferenceBranchInstructionFields WBUInstructionContract GeneralCommitObservation MscratchInstructionFields ReferenceSLLWGuardExclusion.
From NutProof Require ReferenceADDINoExceptionUnblocked ReferenceADDThreeViewIndices ReferenceADDIThreeViewFields IMNoExceptionSelectedArithmeticWB ReferenceBranchSelection IMRegisterArithmeticReferenceViews IMCNoExceptionBranchFU.

Module IMCNoExceptionSelectedBranchFU.















Section Actual.
Context choices inputs initial current records
 (Execution:NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Let dut:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Let tokens:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current.
Let stores:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current.
Let states:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current.
Let previous:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current.
Let edge_inputs:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current.
Theorem selected_ex_fu middle_inputs middle_states reference_inputs reference_states
 (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 3 0.
Proof.
 move=>Bound Slot Selected.
 have Origin:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_origin choices inputs initial current records Execution.
 have Trace:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.actual_trace choices inputs initial current records Execution.
 have[Valid[_ Decode]]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Selected.
 have[Reset[Flush Consume]]:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores Origin owner Slot.
 have WB:=@WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 have RefWord:=@GeneralCommitObservation.reference_instruction_two_views_general choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+2)states middle_inputs middle_states reference_inputs reference_states middle reference.
 change(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7920%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle)))in RefWord.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n)reference(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.member n Bound)Selected.
 rewrite(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.mask n Bound)(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.literal n Bound)Decode RefWord WB
  MscratchInstructionFields.MscratchInstructionFields.checker_expression_low
  !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
  !(low_low _ (erefl true:64<=64)) !(low_low _ (erefl true:32<=32))
  (low_low _ (erefl true:32<=64))in Match.
 have Pattern:NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut))by exact Match.
 have Word:=@NutProof.IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.owner_word choices inputs initial current records Execution owner issue Slot At.
 rewrite Word in Pattern. apply(proj1(DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_fit n _))in Pattern.
 have Normal:=NutProof.IMCNoExceptionBranchFU.IMCNoExceptionBranchFU.normal_fu NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k states tokens stores(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)previous edge_inputs dut owner issue Init Domain Trace Slot At Reset Flush n Bound Pattern.
 exact Normal.
Qed.
End Actual.
End IMCNoExceptionSelectedBranchFU.
