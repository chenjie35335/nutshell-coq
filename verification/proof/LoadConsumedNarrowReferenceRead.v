From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadConsumedReceiptOwner LoadNarrowReferenceReceiptRead LoadSelectedNarrowRecordedInstruction LoadSynchronizedReceiptExecution ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect.
Module LoadConsumedNarrowReferenceRead.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module E:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module O:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module Shape:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module Read:=LoadNarrowReferenceReceiptRead.LoadNarrowReferenceReceiptRead.
Module Owner:=LoadConsumedReceiptOwner.LoadConsumedReceiptOwner.
Module Select:=LoadSelectedNarrowRecordedInstruction.LoadSelectedNarrowRecordedInstruction.
Module LD:=ReferenceLDDataShape.ReferenceLDDataShape.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_consumed_reference_data kind choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state(P.actual choices current))) ->
 Owner.pending_consumed_receipt choices inputs initial current captured ->
 exists owner issue,J.capture_token captured=Some owner /\P.stores choices current owner=Some issue /\
 T.wb_token(P.tokens choices current)=Some owner /\
 is_zero(Store.acc 8781%num(A.lane_store after))=false /\
 low 3(Store.acc(Shape.address kind)(A.lane_store after))=low 3(O.captured_address captured) /\
 Store.acc(Shape.leaf kind)(A.lane_store after)=N.calculate kind(LD.read_shift(O.captured_address captured)value).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected IH Boundary.
 have Actual:=S.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Trace:=E.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)Actual.
 have History:=S.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Erased:=S.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history Q.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.cycle choices current)(P.states choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)(H.erase((Some captured,value)::tail))
  (P.cache choices current)(P.query choices current)(P.output choices current).
 { rewrite Erased. exact Trace. }
 have Cases:=Read.actual_receipt_read_cases kind choices inputs initial(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)next_inputs next_states
  (P.actual choices current)after(P.tokens choices current)(P.stores choices current)events(P.entry choices current)((Some captured,value)::tail)
  (P.cache choices current)(P.query choices current)(P.output choices current)Ledger Initialize Along History DataTrace Evaluate Selected IH.
 destruct Cases as[Empty|[label[head_value[head_tail[Records Cases]]]]];first discriminate Empty.
 injection Records as SameLabel SameValue SameTail. subst label. subst head_value. subst head_tail.
 destruct Cases as[owner[issue[Token[Recorded Data]]]].
 have WB:=Owner.recorded_receipt_is_wb choices inputs initial current captured owner issue Actual Recorded Token Boundary.
 exists owner,issue. split;first exact Token. split;first exact Recorded. split;first exact WB.
 destruct Data as[Different|Data];last exact Data.
 exfalso. apply Different.
 have[actual[Slot Reset]]:=Select.selected_owner_reset kind choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)next_inputs next_states
  (P.tokens choices current)(P.stores choices current)events Ledger(P.actual choices current)after Evaluate Selected.
 have[_ ResetAlias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices current))(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current).
 change((if is_zero(Store.acc 7922%num(A.lane_store(P.actual choices current)))then T.wb_token(P.tokens choices current)else None)=Some owner).
 by rewrite ResetAlias Reset WB.
Qed.
End LoadConsumedNarrowReferenceRead.
Print Assumptions LoadConsumedNarrowReferenceRead.actual_consumed_reference_data.
