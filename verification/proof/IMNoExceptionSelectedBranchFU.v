From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionArithmeticFU LoadSynchronizedReceiptExecution EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw EXMemoryPendingFlowExecution EXMemoryRequestPipelineOwner ReferenceMInstructionThreeViews ReferenceMInstructionFields WordAddCaptureCausality CSRResetBubbles MscratchPhaseControl WBUControlFields RFPhaseMixedMAllCAddiwTrace WordAddCausalMixedStep MInstructionCausalMixedStep.
From NutProof Require DUTBranchSelectedOperands ReferenceBranchInstructionFields WBUInstructionContract GeneralCommitObservation MscratchInstructionFields ReferenceSLLWGuardExclusion.
From NutProof Require ReferenceADDINoExceptionUnblocked ReferenceADDThreeViewIndices ReferenceADDIThreeViewFields IMNoExceptionSelectedArithmeticWB ReferenceBranchSelection IMRegisterArithmeticReferenceViews IMNoExceptionBranchFU.

Module IMNoExceptionSelectedBranchFU.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module I:=ReferenceBranchSelection.ReferenceBranchSelection.
Module B:=BranchInstruction.BranchInstruction.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module FU:=IMNoExceptionBranchFU.IMNoExceptionBranchFU.
Module Legacy:=RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.
Section Actual.
Context choices inputs initial current records
 (Execution:S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Let dut:=Point.actual choices current.
Let k:=Point.cycle choices current.
Let tokens:=Point.tokens choices current.
Let stores:=Point.stores choices current.
Let states:=Point.states choices current.
Let previous:=Point.previous choices current.
Let edge_inputs:=Point.inputs choices current.
Theorem selected_ex_fu middle_inputs middle_states reference_inputs reference_states
 (middle:V.edge_view choices(F.Cycle k.+1)states middle_inputs middle_states)
 (reference:V.edge_view choices(F.Cycle k.+2)middle_states reference_inputs reference_states)owner n:
 n<6 ->T.ex_token tokens=Some owner ->is_zero(Store.acc(I.guard n)(A.lane_store reference))=false ->Store.acc 7967%num(A.lane_store dut)=from_nat 3 0.
Proof.
 move=>Bound Slot Selected.
 have Origin:=@O.actual_origin choices inputs initial current records Execution.
 have Trace:=@O.actual_trace choices inputs initial current records Execution.
 have[Valid[_ Decode]]:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction reference n Bound Selected.
 have[Reset[Flush Consume]]:=@O.selected_gates choices current middle_inputs middle_states reference_inputs reference_states middle reference Valid.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores Origin owner Slot.
 have WB:=@WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices(F.Cycle k)(F.Cycle k.+1)previous edge_inputs states middle_inputs middle_states dut middle Consume.
 have RefWord:=@GeneralCommitObservation.reference_instruction_two_views_general choices(F.Cycle k.+1)(F.Cycle k.+2)states middle_inputs middle_states reference_inputs reference_states middle reference.
 change(Store.acc 9773%num(A.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7920%num(A.lane_store middle)))in RefWord.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(I.row n)reference(I.member n Bound)Selected.
 rewrite(I.mask n Bound)(I.literal n Bound)Decode RefWord WB
  MscratchInstructionFields.MscratchInstructionFields.checker_expression_low
  !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
  !(low_low _ (erefl true:64<=64)) !(low_low _ (erefl true:32<=32))
  (low_low _ (erefl true:32<=64))in Match.
 have Pattern:B.branch_pattern n(Store.acc 7678%num(A.lane_store dut))by exact Match.
 have Word:=@O.owner_word choices inputs initial current records Execution owner issue Slot At.
 rewrite Word in Pattern. apply(proj1(DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_fit n _))in Pattern.
 have Normal:=FU.normal_fu Q.LoadQueue choices inputs initial k states tokens stores(Point.entry choices current)(Point.labels choices current)(Point.cache choices current)(Point.query choices current)(Point.output choices current)previous edge_inputs dut owner issue Init Domain Trace Slot At Reset Flush n Bound Pattern.
 exact Normal.
Qed.
End Actual.
Print Assumptions selected_ex_fu.
End IMNoExceptionSelectedBranchFU.
