From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadSynchronizedHeadWBMerge LoadAcceptedNonAtomicControls LoadSelectedLDRecordedInstruction MemoryReceiptLDFunction LoadLDResponseFunction LoadReceiptRequestCause EXFunctionPacketOrigin.
Module LoadSynchronizedLDHeadData.

















Definition store {choices}(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Theorem actual_ld_head_data choices inputs initial current captured value tail next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)
 events owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::]
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 exists before response steps,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured /\
 value=LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)) /\
 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)<>Some owner \/
  is_zero(Store.acc 8256%num(store before))=false \/Store.acc 8025%num(store current)=value).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB.
 have CurrentExecution:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  current((Some captured,value)::tail)Execution.
 have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)CurrentExecution.
 have DataHistory:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.data_history choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have Erased:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.erased_labels choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have DataTrace:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase((Some captured,value)::tail))
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current).
 { rewrite Erased. exact Trace. }
 have Request:=NutProof.LoadReceiptRequestCause.LoadReceiptRequestCause.actual_member_request choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)((Some captured,value)::tail)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)captured value
  Initialize Along DataHistory DataTrace(or_introl Logic.eq_refl).
 destruct Request as[other[issue[descriptor[reference[OtherToken[Recorded[FU[Descriptor[Function[Pattern Rest]]]]]]]]]].
 rewrite Token in OtherToken. injection OtherToken as Same. subst other.
 have LDPattern:=LoadSelectedLDRecordedInstruction.LoadSelectedLDRecordedInstruction.selected_same_wb_instruction
  choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)
  next_inputs next_states(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)after owner issue
  Ledger Evaluate Selected WB Recorded.
 have Tag:=MemoryReceiptLDFunction.MemoryReceiptLDFunction.actual_ld_descriptor_function descriptor(Store.acc 8378%num issue)Descriptor Pattern LDPattern.
 have Function3:firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 3 by rewrite Function Tag.
 have Births:=NutProof.LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.actual_completed_births choices inputs initial current((Some captured,value)::tail)Initialize Along Execution.
 have Birth:=List.Forall_inv Births.
 have[before[response[steps[Born[Path[Entry[Payload Cases]]]]]]]:=
  NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.labeled_head_wb_merge choices inputs initial current captured value owner Initialize Along Birth Token WB.
 exists before,response,steps. split;first exact Born. split;first exact Path. split;first exact Entry. split;first exact Payload.
 destruct(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response))as[actual|]eqn:Slot.
 - destruct(Nat.eq_dec actual owner)as[Same|Different].
   + subst actual. right.
     have ResponseExecution:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
     have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response ResponseExecution.
     have Age:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound choices
      (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)owner Origin Slot.
     have NatAge:Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)by apply/ltP;exact Age.
     have Map:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.ancestor_preserves_older_issue NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial
      (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current owner Path NatAge.
     have ResponseRecorded:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response owner=Some issue.
     { rewrite -Map. exact Recorded. }
     have[ActualFunction Full]:=LoadLDResponseFunction.LoadLDResponseFunction.same_owner_response_function
      NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)
      (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)
      (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
      owner issue Initialize Along ResponseExecution Slot ResponseRecorded Function3.
     destruct Cases as[Departed|[Previous|[Partial|Data]]].
     * exfalso. apply Departed. assumption || reflexivity.
     * left. exact Previous.
     * exfalso. rewrite Full in Partial. discriminate Partial.
     * right.
       have Result:=LoadAcceptedNonAtomicControls.LoadAcceptedNonAtomicControls.execution_accepted_result
        NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)
        (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)
        (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
        value Initialize Along ResponseExecution.
       rewrite Result Full in Data. exact Data.
   + left. move=>Equal. inversion Equal. contradiction.
 - left. discriminate.
Qed.
Print Assumptions actual_ld_head_data.
End LoadSynchronizedLDHeadData.
