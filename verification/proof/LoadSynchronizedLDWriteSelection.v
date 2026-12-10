From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadAcceptedWriteIntent LoadRecordedWritebackFields ReferenceLDDestination LoadSynchronizedLDHeadData LoadLDResponseFunction.
Module LoadSynchronizedLDWriteSelection.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module SC:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.
Module Merge:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Cause:=LoadReceiptRequestCause.LoadReceiptRequestCause.
Module E:=EXFunctionHistory.EXFunctionHistory.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Lemma accepted_point_ex_controls choices inputs initial before response captured owner issue:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 P.entry choices response=Some captured ->J.capture_token captured=Some owner ->T.ex_token(P.tokens choices response)=Some owner ->
 P.stores choices response owner=Some issue ->Store.acc 8333%num issue=[::true] ->
 is_zero(Store.acc 8256%num(store before))=true ->
 Store.acc 41698%num(store response)=[::true] /\
 Store.acc 7962%num(store response)=C.fit(Fuint 5)(Store.acc 8332%num issue) /\Store.acc 8320%num(store response)=[::false].
Proof.
 move=>Initialize Along Link Enqueue Entry Token Slot Recorded WEN Incomplete.
 have Execution:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Link.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured0 queued credit pending buffered v0 v1 Past Prefix History].
 cbn[P.point_of P.actual]in Enqueue.
 have Accepted:is_zero(Store.acc 9358%num(A.lane_store v1))=false.
 { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
   change(lsb(Store.acc 9358%num(A.lane_store v1))=true)in Enqueue. exact Enqueue. }
 exact(proj2(LoadAcceptedWriteIntent.LoadAcceptedWriteIntent.accepted_ex_controls choices inputs initial k older i0 s0 i1 s1
  v0 v1 _ _ _ _ _ _ _ captured owner issue Initialize Along Execution Accepted Entry Token Slot Recorded WEN Incomplete)).
Qed.

Lemma actual_link_write_controls q choices initial whole response next issue:
 P.link q choices initial whole response next ->
 Store.acc 8256%num(store response)=[::true] ->
 is_zero(Store.acc 1297%num(store response))=true ->
 Store.acc 41698%num(store response)=[::true] ->
 Store.acc 7962%num(store response)=C.fit(Fuint 5)(Store.acc 8332%num issue) ->
 Store.acc 8320%num(store response)=[::false] ->
 Store.acc 8029%num(store next)=[::true] /\Store.acc 8027%num(store next)=C.fit(Fuint 5)(Store.acc 8332%num issue).
Proof.
 move=>Link Consume Reset Enabled Destination Flush.
 destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Past Prefix History].
 cbn[P.point_of P.actual store]in Consume,Reset,Enabled,Destination,Flush|-*.
 have Active:is_zero(Store.acc 8256%num(A.lane_store v0))=false by rewrite Consume.
 have NoFlush:is_zero(Store.acc 8320%num(A.lane_store v0))=true by rewrite Flush.
 have[_[Target Payload]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Active.
 have Live:=WBUValidCycle.WBUValidCycle.valid_two_views choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Active Reset NoFlush.
 have WBPayload:Store.acc 7875%num(A.lane_store v1)=[::true]by rewrite Payload Enabled.
 split.
 - exact(WBUControlContract.WBUControlContract.rfwen_from_payload_and_valid v1 WBPayload Live).
 - by rewrite Target Destination L.fit_idempotent.
Qed.

Lemma same_wb_reference_rd choices k older i0 s0 i1 s1 tokens stores events
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)owner issue:
 ledger_history choices k s0 tokens stores events ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->
 T.wb_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 15936%num(A.lane_store after)=extract 11 7(Store.acc 8378%num issue).
Proof.
 move=>Ledger Evaluate Selected WB Recorded.
 have[actual[Checker Reset]]:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.selected_owner_reset
  choices k older i0 s0 i1 s1 tokens stores events Ledger before after Evaluate Selected.
 have Slot:=Checker.
 change((if is_zero(Store.acc 7922%num(A.lane_store before))then T.wb_token tokens else None)=Some actual)in Checker.
 have[_ Alias]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle k)older i0 s0 before.
 rewrite Alias Reset WB in Checker. injection Checker as Same. subst actual.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[last[_[_[Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens
  (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores Origin).
 have RecordedNext:E.record_issue k(A.lane_store before)stores owner=Some issue.
 { rewrite(E.record_issue_old k _ stores _ owner Bound WB). exact Recorded. }
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have NextOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[actual_issue[At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word
  choices k.+1 s1 _ _ (V.view_state after)owner NextOrigin(V.view_root after)Slot.
 rewrite RecordedNext in At. injection At as Same. subst actual_issue.
 rewrite(ReferenceLDDestination.ReferenceLDDestination.actual_field after Selected)Word.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl).
Qed.

Theorem actual_head_write_selection choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)
 events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::]
  (P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc 28347%num(A.lane_store after))=false ->
 J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 exists before response steps,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current /\
 (T.ex_token(P.tokens choices response)<>Some owner \/
  is_zero(Store.acc 8256%num(store before))=false \/
  (Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=Store.acc 15936%num(A.lane_store after))).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB.
 have CurrentExecution:=S.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail)Execution.
 have CurrentOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial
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
 have[PacketRD PacketWEN]:=LoadRecordedWritebackFields.LoadRecordedWritebackFields.actual_recorded_fields
  choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)owner issue 3
  CurrentOrigin Recorded Unit(erefl true)LDPattern.
 have RefRD:=same_wb_reference_rd choices(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)
  next_inputs next_states(P.tokens choices current)(P.stores choices current)events(P.actual choices current)after owner issue Ledger Evaluate Selected WB Recorded.
 have Tag:=MemoryReceiptLDFunction.MemoryReceiptLDFunction.actual_ld_descriptor_function descriptor(Store.acc 8378%num issue)Descriptor Pattern LDPattern.
 have Function3:C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 3 by rewrite Function Tag.
 have Births:=SC.actual_completed_births choices inputs initial current((Some captured,value)::tail)Initialize Along Execution.
 have Birth:=List.Forall_inv Births.
 destruct Birth as[before[response[steps[Born[Path[Normal[Enqueue[Label[Payload Completion]]]]]]]]].
 destruct Completion as[actual_capture[actual_owner[actual_issue[Entry[Captured[RecordedBirth Cases]]]]]].
 change(Some captured=P.entry choices response)in Label.
 rewrite Entry in Label. injection Label as Same. subst actual_capture.
 rewrite Token in Captured. injection Captured as Same. subst actual_owner.
 exists before,response,steps. split;first exact Born. split;first exact Path.
 destruct(T.ex_token(P.tokens choices response))as[actual|]eqn:Slot.
 - destruct(Nat.eq_dec actual owner)as[Same|Different].
   + subst actual. right.
     case Incomplete:(is_zero(Store.acc 8256%num(store before)));last by left.
     right.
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
     destruct Cases as[Departed|[Previous|[Partial|[Consume WBNext]]]].
     * exfalso. apply Departed. assumption || reflexivity.
     * change(is_zero(Store.acc 8256%num(store before))=false)in Previous.
       rewrite Incomplete in Previous. discriminate Previous.
     * exfalso. rewrite Full in Partial. discriminate Partial.
     * have Reset:is_zero(Store.acc 1297%num(store response))=true.
       { rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset(P.actual choices response)Q.LoadQueue). exact Normal. }
       rewrite Reset in WBNext.
       have[Enabled[Destination Flush]]:=accepted_point_ex_controls choices inputs initial before response captured owner issue
        Initialize Along Born Enqueue Entry Token Slot ResponseRecorded PacketWEN Incomplete.
       have[Fresh|[next[rest[Steps[Link Tail]]]]]:=SC.birth_outgoing Q.LoadQueue choices initial
        (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
       -- destruct Fresh as[Zero Same]. subst current. exfalso.
          exact(Merge.ex_wb_distinct Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response owner ResponseExecution Slot WB).
       -- have NextWB:T.wb_token(P.tokens choices next)=Some owner.
          { rewrite(Merge.link_tokens Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link). exact WBNext. }
          have NextExecution:=PF.link_right_execution Q.LoadQueue choices initial
           (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next Link.
          have NextOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial
           (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)next NextExecution.
          have[Zero Same]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point Q.LoadQueue choices initial
           (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current owner Tail NextOrigin NextWB WB.
          have[WEN RD]:=actual_link_write_controls Q.LoadQueue choices initial
           (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next issue Link Consume Reset Enabled Destination Flush.
          split.
          ++ rewrite -Same. exact WEN.
          ++ have Stores:store next=store current:=f_equal(@store choices)Same.
             rewrite Stores in RD.
             rewrite RD PacketRD(L.fit_at_width 5 _ (size_extract 11 7 _)). symmetry. exact RefRD.
   + left. move=>Equal. inversion Equal. contradiction.
 - left. discriminate.
Qed.
Print Assumptions actual_head_write_selection.
End LoadSynchronizedLDWriteSelection.
