From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSelectedNarrowRecordedInstruction ReferenceNarrowLoadOperandSum MemoryReceiptNarrowFunction LoadNarrowWriteSelection DUTLoadFormatGuards LoadSynchronizedLDWriteSelection LoadRetainedOwnerPreviousIncomplete LoadRecordedWritebackFields LoadLDResponseFunction.
Module LoadSynchronizedNarrowPacket.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module SC:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module I:=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.
Module Cause:=LoadReceiptRequestCause.LoadReceiptRequestCause.
Module MQ:=MemoryQueueHistory.MemoryQueueHistory.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Lemma selected_head_issue(kind:K.kind) choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 exists issue,P.stores choices current owner=Some issue /\
 C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(K.code kind) /\
 Store.acc 8332%num issue=extract 11 7(Store.acc 8378%num issue) /\Store.acc 8333%num issue=[::true] /\
 Store.acc 15936%num(A.lane_store after)=extract 11 7(Store.acc 8378%num issue).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB.
 have CurrentExecution:=S.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current CurrentExecution.
 have Trace:=EF.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)CurrentExecution.
 have History:=S.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Erased:=S.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.cycle choices current)(P.states choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)(H.erase((Some captured,value)::tail))
  (P.cache choices current)(P.query choices current)(P.output choices current).
 { rewrite Erased. exact Trace. }
 have Request:=Cause.actual_member_request choices inputs initial(P.cycle choices current)(P.states choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)((Some captured,value)::tail)
  (P.cache choices current)(P.query choices current)(P.output choices current)captured value
  Initialize Along History DataTrace(or_introl Logic.eq_refl).
 destruct Request as[other[issue[descriptor[reference[OtherToken[Recorded[Unit[Descriptor[Function[Pattern Rest]]]]]]]]]].
 rewrite Token in OtherToken. injection OtherToken as Same. subst other.
 have LDPattern:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.selected_same_wb_instruction kind
  choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)
  next_inputs next_states(P.tokens choices current)(P.stores choices current)events(P.actual choices current)after owner issue
  Ledger Evaluate Selected WB Recorded.
 have Tag:=MemoryReceiptNarrowFunction.MemoryReceiptNarrowFunction.actual_narrow_descriptor_function kind descriptor(Store.acc 8378%num issue)Descriptor Pattern LDPattern.
 have Function3:C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(K.code kind) by rewrite Function Tag.
 have[PacketRD PacketWEN]:=LoadRecordedWritebackFields.LoadRecordedWritebackFields.actual_recorded_fields
  choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)owner issue(K.code kind)
  Origin Recorded Unit(NS.code_bound kind)LDPattern.
 have RefRD:=LoadNarrowWriteSelection.LoadNarrowWriteSelection.same_wb_reference_rd kind
  choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)
  next_inputs next_states(P.tokens choices current)(P.stores choices current)events(P.actual choices current)after owner issue Ledger Evaluate Selected WB Recorded.
 exists issue. exact(conj Recorded(conj Function3(conj PacketRD(conj PacketWEN RefRD)))).
Qed.

Print Assumptions selected_head_issue.
End LoadSynchronizedNarrowPacket.
