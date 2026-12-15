From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require CompressedLoadSelectedInstruction CompressedLoadRecordedPacket LoadAcceptedWBAncestorMerge LoadReceiptRequestCause LoadSynchronizedReceiptExecution.
Module CompressedLoadSynchronizedPacket.

















Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.



Lemma selected_head_issue op choices inputs initial current captured value tail next_inputs next_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists issue,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue /\
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.function op) /\
 Store.acc 8332%num issue=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 8378%num issue) /\Store.acc 8333%num issue=[::true] /\
 CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 8378%num issue).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Load Selected Token WB.
 have CurrentExecution:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current CurrentExecution.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)CurrentExecution.
 have History:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Erased:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current).
 { rewrite Erased. exact Trace. }
 have Request:=LoadReceiptRequestCause.LoadReceiptRequestCause.actual_member_request choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)((Some captured,value)::tail)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)captured value
  Initialize Along History DataTrace(or_introl Logic.eq_refl).
 destruct Request as[other[issue[descriptor[reference[OtherToken[Recorded[Unit[Descriptor[Function[Pattern Rest]]]]]]]]]].
 rewrite Token in OtherToken. injection OtherToken as Same. subst other.
 have[CPattern Raw]:=CompressedLoadSelectedInstruction.CompressedLoadSelectedInstruction.selected_same_wb_instruction op
  choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  next_inputs next_states(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)after owner issue
  Ledger Evaluate Selected WB Recorded.
 have[PacketRD[PacketWEN PacketFunction]]:=CompressedLoadRecordedPacket.CompressedLoadRecordedPacket.actual_recorded_packet choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)Origin owner issue op Recorded Unit Load CPattern.
 have Function3:LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.function op).
 { rewrite PacketFunction. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ (size_from_nat 7 _)). }
 have RefRD:CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 8378%num issue).
 { rewrite Raw. destruct op;unfold CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination;
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl);reflexivity. }
 exists issue. exact(conj Recorded(conj Function3(conj PacketRD(conj PacketWEN RefRD)))).
Qed.


End CompressedLoadSynchronizedPacket.
