From Coq Require Import List ZArith PeanoNat Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadDepartedBirthTimestamp LoadSynchronizedNarrowPacket LoadPartialEpochPointHold LoadPartialSlotPointConsume LoadNarrowPartialSlotEffects LoadNarrowResponseFunction LoadNarrowFunctionPartial LoadAcceptedRawResponse EXMemoryAcceptedEpochContext EXMemoryPendingOwnerEpochTrap MemoryReceiptDoubleCapturedAlignment LoadSelectedNarrowRecordedInstruction ReferenceNarrowLoadOperandSum MemoryReceiptNarrowFunction LoadNarrowWriteSelection DUTLoadFormatGuards LoadSynchronizedLDWriteSelection LoadRetainedOwnerPreviousIncomplete LoadRecordedWritebackFields LoadLDResponseFunction.
Module LoadSynchronizedNarrowEffects.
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
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module Packet:=LoadSynchronizedNarrowPacket.LoadSynchronizedNarrowPacket.
Module Hold:=LoadPartialEpochPointHold.LoadPartialEpochPointHold.
Module Consume:=LoadPartialSlotPointConsume.LoadPartialSlotPointConsume.
Module Effects:=LoadNarrowPartialSlotEffects.LoadNarrowPartialSlotEffects.
Module CC:=EXMemoryAcceptedEpochContext.EXMemoryAcceptedEpochContext.
Module CH:=EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.
Module Ref:=ReferenceLDDataShape.ReferenceLDDataShape.
Module Narrow:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module O:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.
Module MQ:=MemoryQueueHistory.MemoryQueueHistory.
Definition observation_control choices inputs initial(current:P.point choices)captured:Prop:=
 forall before response steps,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current ->
 MQ.normal(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 MQ.enqueue(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 P.entry choices response=Some captured ->
 ~CH.current_epoch_trap Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response /\
 forall slot,P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot ->
 is_zero(Store.acc 42680%num(store slot))=true /\is_zero(Store.acc 1297%num(store slot))=true.
Lemma link_payload choices initial whole before response:
 P.link Q.LoadQueue choices initial whole before response ->
 MQ.enqueue(MQ.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true ->
 LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response))=C.fit(Fuint 64)(Store.acc 1064%num(store response)).
Proof.
 move=>Link Accepted. destruct Link as[k older i0 s0 i1 s1 tok origin captured labels cache query output v0 v1 E Prefix History].
 cbn[P.point_of P.actual store]in Accepted|-*.
 have AcceptedWord:is_zero(Store.acc 9358%num(A.lane_store v1))=false.
 { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
   change(lsb(Store.acc 9358%num(A.lane_store v1))=true)in Accepted. exact Accepted. }
 exact(proj1(LoadAcceptedRawResponse.LoadAcceptedRawResponse.accepted_payload choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 AcceptedWord)).
Qed.
Theorem actual_narrow_effects kind choices inputs initial current captured value tail next_inputs next_states
 (after:V.edge_view choices(F.Cycle(P.cycle choices current).+1)(P.states choices current)next_inputs next_states)events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events ->
 R.eval_module choices(F.Cycle(P.cycle choices current).+1)1[::lo_module_0]0%num[::](P.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc(NS.guard kind)(A.lane_store after))=false ->J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 observation_control choices inputs initial current captured ->
 Store.acc 8025%num(store current)=Narrow.calculate kind(Ref.read_shift(O.captured_address captured)value) /\
 Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=Store.acc 15936%num(A.lane_store after).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
 have[issue[Recorded[PacketFunction[PacketRD[PacketWEN RefRD]]]]]:=Packet.selected_head_issue kind choices inputs initial current captured value tail next_inputs next_states after events owner Initialize Along Execution Ledger Evaluate Selected Token WB.
 have Births:=SC.actual_completed_births choices inputs initial current((Some captured,value)::tail)Initialize Along Execution.
 have Birth:=List.Forall_inv Births.
 destruct Birth as[before[response[steps[Born[Path[Normal[Accepted[Label[Payload Completion]]]]]]]]].
 change(Some captured=P.entry choices response)in Label. have Entry:P.entry choices response=Some captured:=esym Label.
 change(value=LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices response)))in Payload.
 have[EpochClear SlotControl]:=Guard before response steps Born Path Normal Accepted Entry.
 have ActualResponse:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have[credit[e[id[ri[Cache[REntry[RToken[RRecorded[Origin Context]]]]]]]]]:=CC.accepted_receipt_owned_context_or_epoch_trap
  Q.LoadQueue choices inputs initial(P.cycle choices response)(P.previous choices response)(P.inputs choices response)(P.states choices response)(P.actual choices response)
  (P.tokens choices response)(P.stores choices response)(P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)
  Initialize Along ActualResponse Accepted Normal.
 rewrite Entry in REntry. injection REntry as Same. subst e.
 rewrite Token in RToken. injection RToken as Same. subst id.
 destruct Context as[[EX[WBEmpty[State[TrapClear[Reset RawReset]]]]]|Trap].
 2:{ exfalso. apply EpochClear.
     have Eta:P.point_of(P.actual choices response)(P.tokens choices response)(P.stores choices response)(P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)=response by destruct response;reflexivity.
     rewrite Eta in Trap. exact Trap. }
 have Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token.
 have ResponseCycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have ResponseAge:Nat.lt owner(P.cycle choices response)by lia.
 have Map:=PF.ancestor_preserves_older_issue Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current owner Path ResponseAge.
 have RecordedResponse:P.stores choices response owner=Some issue by rewrite -Map.
 have SameIssue:ri=issue by congruence. subst ri.
 have Function:=LoadNarrowResponseFunction.LoadNarrowResponseFunction.same_owner_response_function kind Q.LoadQueue choices inputs initial
  (P.cycle choices response)(P.previous choices response)(P.inputs choices response)(P.states choices response)(P.actual choices response)(P.tokens choices response)(P.stores choices response)(P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)
  owner issue Initialize Along ActualResponse EX RecordedResponse PacketFunction.
 have Partial:=LoadNarrowFunctionPartial.LoadNarrowFunctionPartial.actual_narrow_function_is_partial(P.actual choices response)kind Function.
 have[Fresh|[slot[rest[Steps[Link Tail]]]]]:=SC.birth_outgoing Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
 - destruct Fresh as[Zero Same]. subst current. rewrite WBEmpty in WB. discriminate WB.
 - have[e[id[ri[SameEntry[SameToken[SameRecorded[SourceEX[SourceWB[Incomplete[NextEX[NextWB[NextEntry[NextMode NextPartial]]]]]]]]]]]]]:=Hold.actual_partial_point_hold choices inputs initial response slot Initialize Along Link Accepted Normal Partial EpochClear.
   rewrite Entry in SameEntry. injection SameEntry as Same. subst e. rewrite Token in SameToken. injection SameToken as Same. subst id.
   have[FreshSlot|[writeback[last[Rest[WBLink TailWB]]]]]:=SC.birth_outgoing Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest slot current Tail.
   + destruct FreshSlot as[Zero Same]. subst current. rewrite NextWB in WB. discriminate WB.
   + have[SlotTrap SlotReset]:=SlotControl slot Link.
     have[SlotConsume ProducedWB]:=Consume.actual_partial_point_consumes choices inputs initial response slot writeback captured owner Initialize Along Link WBLink NextEntry Token NextEX Incomplete NextMode NextPartial SlotReset.
     have SlotCycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link.
     have SlotMap:=PF.link_preserves_older_issue Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot owner Link ResponseAge.
     have SlotRecorded:P.stores choices slot owner=Some issue by rewrite SlotMap RecordedResponse.
     have[DConsume[Data[WEN RD]]]:=Effects.actual_partial_slot_effects choices inputs initial response slot writeback captured owner issue kind Initialize Along Link WBLink NextEntry Token NextEX SlotRecorded PacketWEN PacketFunction
      (ltac:(rewrite Incomplete;reflexivity))NextMode SlotTrap SlotReset.
     have WrittenExecution:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback WBLink.
     have WrittenOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)writeback WrittenExecution.
     have[Zero SameWB]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)last writeback current owner TailWB WrittenOrigin ProducedWB WB.
     have Stores:store writeback=store current:=f_equal(@store choices)SameWB.
     change(Store.acc 8025%num(store writeback)=Narrow.calculate kind
      (Ref.read_shift(Store.acc 44957%num(store response))(C.fit(Fuint 64)(Store.acc 1064%num(store response)))))in Data.
     change(Store.acc 8029%num(store writeback)=[::true])in WEN.
     change(Store.acc 8027%num(store writeback)=C.fit(Fuint 5)(Store.acc 8332%num issue))in RD.
     rewrite Stores in Data,WEN,RD.
     have Trace:=EF.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
      (P.cycle choices response)(P.previous choices response)(P.inputs choices response)(P.states choices response)(P.actual choices response)
      (P.tokens choices response)(P.stores choices response)(P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)ActualResponse.
     have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ Trace captured Entry.
     have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace captured Entry.
     have NoTrap:is_zero(Store.acc 42680%num(store response))=true by rewrite TrapClear.
     have[Flush More]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.owner_context
      Q.LoadQueue choices inputs initial(P.cycle choices response)(P.states choices response)(P.tokens choices response)(P.stores choices response)(P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)
      (F.Cycle(P.cycle choices response))(P.previous choices response)(P.inputs choices response)(P.actual choices response)captured owner Initialize Along Trace NoTrap Entry Token EX WBEmpty.
     have[_[_[_[_[_[AddressSame Other]]]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment
      Q.LoadQueue choices inputs initial(P.cycle choices response)(P.states choices response)(P.tokens choices response)(P.stores choices response)(P.entry choices response)(P.labels choices response)(P.cache choices response)(P.query choices response)(P.output choices response)
      (F.Cycle(P.cycle choices response))(P.previous choices response)(P.inputs choices response)(P.actual choices response)captured owner Initialize Along Trace Witness Reached Token EX Flush.
     have CapturedLow:low 3(O.captured_address captured)=low 3(Store.acc 44957%num(J.capture_store captured)).
     { destruct Witness as[old[ins[st[tok[orig[view[Hist[Same[Tok RestWitness]]]]]]]]].
       unfold O.captured_address. rewrite Same(MemoryReceiptDoubleCapturedAlignment.MemoryReceiptDoubleCapturedAlignment.actual_captured_address_low3 view). reflexivity. }
     have Low:low 3(Store.acc 44957%num(store response))=low 3(O.captured_address captured)by rewrite CapturedLow AddressSame.
     have RawPayload:=link_payload choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born Accepted.
     rewrite -RawPayload -Payload in Data. unfold Ref.read_shift in Data|-*. rewrite Low in Data.
     rewrite PacketRD(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 11 7 _)) -RefRD in RD.
     exact(conj Data(conj WEN RD)).
Qed.
End LoadSynchronizedNarrowEffects.
Print Assumptions LoadSynchronizedNarrowEffects.actual_narrow_effects.
