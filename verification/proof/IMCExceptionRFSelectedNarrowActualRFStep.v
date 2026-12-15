From NutProof Require IMCExceptionEpochAlignment IMCExceptionPartialNarrow IMCExceptionRFSelectedNarrowActualReferenceData IMCExceptionRFTurn.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require IMStrictLinkedCheckerWindow IMCCompressedLoadObservationControl LoadConsumedNarrowReferenceRead LoadNarrowRFWriteCompatibility ReferenceNarrowReadReady ReferenceNarrowDestination ReferenceNarrowLoadDataMasks RFPhaseBitwiseWritebackStep LoadConsumedReceiptOwner LoadNarrowReferenceReceiptRead LoadSelectedNarrowRecordedInstruction LoadSynchronizedReceiptExecution ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module IMCExceptionRFSelectedNarrowActualRFStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_joint_step kind choices inputs initial current next records events:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) current next ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current next ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices next))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices next)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices next) ->
 is_zero(Store.acc(ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices next)))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices next)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices next)).
Proof.
 move=>Initialize Along Domain Execution Link Ledger Evaluate Selected IH Reset.
 have[owner[issue[captured[value[Records[Token[Recorded[WB[Read[Low RefData]]]]]]]]]]:=IMCExceptionRFSelectedNarrowActualReferenceData.IMCExceptionRFSelectedNarrowActualReferenceData.actual_reference_data kind choices inputs initial current next records events Initialize Along Domain Execution Link Evaluate Ledger IH Selected Reset.
 have[after[StoreAfter StateAfter]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current next Link.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current next Link.
 have Eval:=Evaluate. rewrite Cycle in Eval.
 have Active:is_zero(Store.acc(ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false by rewrite StoreAfter.
 have[reset_owner[_ CurrentReset]]:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.selected_owner_reset kind choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices next)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices next)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events Ledger(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)after Eval Active.
 have Observation:IMCExceptionPartialNarrow.IMCExceptionPartialNarrow.owner_epoch choices inputs initial current captured.
 { move=>birth response steps Born Path Normal Accepted Entry.
   exact(IMCExceptionEpochAlignment.IMCExceptionEpochAlignment.epoch_safe choices inputs initial Initialize Along
      (proj1 (proj1 Domain)) MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue response). }
 rewrite Records in Execution.
 have[Data[WEN RD]]:=IMCExceptionPartialNarrow.IMCExceptionPartialNarrow.actual_narrow_effects kind choices inputs initial current captured value[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices next)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices next)after events owner Initialize Along Execution Ledger Eval Active Token WB (proj1 (proj2 (proj2 Domain))) (proj1 (proj2 (proj1 Domain))) Observation.
 have Ready:=ReferenceNarrowReadReady.ReferenceNarrowReadReady.actual_read_ready after kind Active ltac:(rewrite StoreAfter;exact Read).
 rewrite -StoreAfter in RefData,Reset.
 rewrite -StateAfter.
 have RDWidth:size(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after))= 5.
 { by rewrite(ReferenceNarrowDestination.ReferenceNarrowDestination.actual_field kind after Active)size_extract. }
 have ValueWidth:size(DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value))= 64:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate_size kind _.
 have LowValue:low 64(DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value))=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value)by rewrite -{1}ValueWidth low_size.
 move=>p d DMember RMember Index.
 apply(proj2(LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.actual_lane_iff kind choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices next)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices next)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events Ledger(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)after p d Eval Active IH DMember RMember Index)).
 unfold LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.lane_criterion.
 rewrite -(ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.actual_response_leaf after kind)RefData Data(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ValueWidth)LowValue.
 have Match:=RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.destination_match(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after))(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)RDWidth
  (RFPhaseBitwiseWritebackStep.RFPhaseBitwiseWritebackStep.lane_bound p DMember).
 have Selection:LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.dut_selected p(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after))).
 { unfold LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.dut_selected. rewrite WEN RD.
   change((Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p))=(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))). exact Match. }
 rewrite Selection /LoadNarrowRFWriteCompatibility.LoadNarrowRFWriteCompatibility.reference_selected Ready /=.
 unfold MisaRFWriteCompatibility.MisaRFWriteCompatibility.compatible. rewrite Reset.
 case:(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)));[reflexivity|exact Logic.I].
Qed.
End IMCExceptionRFSelectedNarrowActualRFStep.
