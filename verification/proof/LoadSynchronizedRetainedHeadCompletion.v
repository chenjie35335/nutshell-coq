From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedLDWriteSelection LoadRetainedOwnerPreviousIncomplete LoadRecordedWritebackFields LoadLDResponseFunction.
Module LoadSynchronizedRetainedHeadCompletion.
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

Definition head_completion choices inputs initial(current:P.point choices)captured value after_store owner:Prop:=
 exists issue before response steps,
 P.stores choices current owner=Some issue /\
 Store.acc 8332%num issue=extract 11 7(Store.acc 8378%num issue) /\Store.acc 8333%num issue=[::true] /\
 Store.acc 15936%num after_store=extract 11 7(Store.acc 8378%num issue) /\
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 MQ.normal(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 MQ.enqueue(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 P.entry choices response=Some captured /\J.capture_token captured=Some owner /\
 value=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)) /\
 (T.ex_token(P.tokens choices response)<>Some owner \/
  (P.stores choices response owner=Some issue /\T.ex_token(P.tokens choices response)=Some owner /\
   is_zero(Store.acc 8256%num(store before))=true /\Store.acc 45304%num(store response)=[::false] /\
   Store.acc 8256%num(store response)=[::true] /\
   T.wb_token(T.advance_tokens(P.cycle choices response)(store response)(P.tokens choices response))=
    (if is_zero(Store.acc 1297%num(store response))then Some owner else None))).

Lemma selected_head_issue choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 exists issue,P.stores choices current owner=Some issue /\
 C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 3 /\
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
 have LDPattern:=LoadSelectedLDRecordedInstruction.LoadSelectedLDRecordedInstruction.selected_same_wb_instruction
  choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)
  next_inputs next_states(P.tokens choices current)(P.stores choices current)events(P.actual choices current)after owner issue
  Ledger Evaluate Selected WB Recorded.
 have Tag:=MemoryReceiptLDFunction.MemoryReceiptLDFunction.actual_ld_descriptor_function descriptor(Store.acc 8378%num issue)Descriptor Pattern LDPattern.
 have Function3:C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 3 by rewrite Function Tag.
 have[PacketRD PacketWEN]:=LoadRecordedWritebackFields.LoadRecordedWritebackFields.actual_recorded_fields
  choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)owner issue 3
  Origin Recorded Unit(erefl true)LDPattern.
 have RefRD:=LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.same_wb_reference_rd
  choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)
  next_inputs next_states(P.tokens choices current)(P.stores choices current)events(P.actual choices current)after owner issue Ledger Evaluate Selected WB Recorded.
 exists issue. exact(conj Recorded(conj Function3(conj PacketRD(conj PacketWEN RefRD)))).
Qed.

Theorem actual_head_completion choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 head_completion choices inputs initial current captured value(A.lane_store after)owner.
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB.
 have[issue[Recorded[Function3[PacketRD[PacketWEN RefRD]]]]]:=selected_head_issue choices inputs initial current captured value tail next_inputs next_states
  after events owner Initialize Along Execution Ledger Evaluate Selected Token WB.
 have Births:=SC.actual_completed_births choices inputs initial current((Some captured,value)::tail)Initialize Along Execution.
 have Birth:=List.Forall_inv Births.
 destruct Birth as[before[response[steps[Born[Path[Normal[Enqueue[Label[Payload Completion]]]]]]]]].
 destruct Completion as[actual_capture[actual_owner[actual_issue[Entry[Captured[RecordedBirth Cases]]]]]].
 change(Some captured=P.entry choices response)in Label.
 change(value=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)))in Payload.
 rewrite Entry in Label. injection Label as Same. subst actual_capture.
 rewrite Token in Captured. injection Captured as Same. subst actual_owner.
 exists issue,before,response,steps.
 split;first exact Recorded. split;first exact PacketRD. split;first exact PacketWEN. split;first exact RefRD.
 split;first exact Born. split;first exact Path. split;first exact Normal. split;first exact Enqueue.
 split;first exact Entry. split;first exact Token. split;first exact Payload.
 destruct(T.ex_token(P.tokens choices response))as[actual|]eqn:Slot.
 - destruct(Nat.eq_dec actual owner)as[Same|Different].
   + subst actual. right.
     have Incomplete:=LoadRetainedOwnerPreviousIncomplete.LoadRetainedOwnerPreviousIncomplete.link_same_owner_previous_incomplete
      Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token Slot.
     have ResponseExecution:=PF.link_right_execution Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
     have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response ResponseExecution.
     have Age:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound choices
      (P.cycle choices response)(P.states choices response)(P.tokens choices response)(P.stores choices response)owner Origin Slot.
     have NatAge:Nat.lt owner(P.cycle choices response)by apply/ltP;exact Age.
     have Map:=PF.ancestor_preserves_older_issue Q.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current owner Path NatAge.
     have ResponseRecorded:P.stores choices response owner=Some issue.
     { rewrite -Map. exact Recorded. }
     have[ActualFunction Full]:=LoadLDResponseFunction.LoadLDResponseFunction.same_owner_response_function
      Q.LoadQueue choices inputs initial(P.cycle choices response)(P.previous choices response)(P.inputs choices response)
      (P.states choices response)(P.actual choices response)(P.tokens choices response)(P.stores choices response)
      (P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)
      owner issue Initialize Along ResponseExecution Slot ResponseRecorded Function3.
     destruct Cases as[Departed|[Previous|[Partial|[Consume NextWB]]]].
     * exfalso. apply Departed. assumption || reflexivity.
     * change(is_zero(Store.acc 8256%num(store before))=false)in Previous.
       change(is_zero(Store.acc 8256%num(store before))=true)in Incomplete.
       rewrite Incomplete in Previous. discriminate Previous.
     * exfalso. rewrite Full in Partial. discriminate Partial.
     * split;first exact ResponseRecorded. split;first reflexivity. split;first exact Incomplete.
       exact(conj Full(conj Consume NextWB)).
   + left. move=>Equal. inversion Equal. contradiction.
 - left. discriminate.
Qed.
Print Assumptions actual_head_completion.
End LoadSynchronizedRetainedHeadCompletion.
