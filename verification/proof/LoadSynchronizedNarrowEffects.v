From Coq Require Import List ZArith PeanoNat Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadDepartedBirthTimestamp LoadSynchronizedNarrowPacket LoadPartialEpochPointHold LoadPartialSlotPointConsume LoadNarrowPartialSlotEffects LoadNarrowResponseFunction LoadNarrowFunctionPartial LoadAcceptedRawResponse EXMemoryAcceptedEpochContext EXMemoryPendingOwnerEpochTrap MemoryReceiptDoubleCapturedAlignment LoadSelectedNarrowRecordedInstruction ReferenceNarrowLoadOperandSum MemoryReceiptNarrowFunction LoadNarrowWriteSelection DUTLoadFormatGuards LoadSynchronizedLDWriteSelection LoadRetainedOwnerPreviousIncomplete LoadRecordedWritebackFields LoadLDResponseFunction.
Module LoadSynchronizedNarrowEffects.
















Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.













Definition observation_control choices inputs initial(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured:Prop:=
 forall before response steps,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured ->
 ~NutProof.EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.current_epoch_trap NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response /\
 forall slot,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot ->
 is_zero(Store.acc 42680%num(store slot))=true /\is_zero(Store.acc 1297%num(store slot))=true.
Lemma link_payload choices initial whole before response:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before response ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true ->
 LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(store response)).
Proof.
 move=>Link Accepted. destruct Link as[k older i0 s0 i1 s1 tok origin captured labels cache query output v0 v1 E Prefix History].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual store]in Accepted|-*.
 have AcceptedWord:is_zero(Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
 { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
   change(lsb(Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=true)in Accepted. exact Accepted. }
 exact(proj1(LoadAcceptedRawResponse.LoadAcceptedRawResponse.accepted_payload choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 AcceptedWord)).
Qed.
Theorem actual_narrow_effects kind choices inputs initial current captured value tail next_inputs next_states
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 observation_control choices inputs initial current captured ->
 Store.acc 8025%num(store current)=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value) /\
 Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Selected Token WB Guard.
 have[issue[Recorded[PacketFunction[PacketRD[PacketWEN RefRD]]]]]:=NutProof.LoadSynchronizedNarrowPacket.LoadSynchronizedNarrowPacket.selected_head_issue kind choices inputs initial current captured value tail next_inputs next_states after events owner Initialize Along Execution Ledger Evaluate Selected Token WB.
 have Births:=NutProof.LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.actual_completed_births choices inputs initial current((Some captured,value)::tail)Initialize Along Execution.
 have Birth:=List.Forall_inv Births.
 destruct Birth as[before[response[steps[Born[Path[Normal[Accepted[Label[Payload Completion]]]]]]]]].
 change(Some captured=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)in Label. have Entry:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured:=esym Label.
 change(value=LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))in Payload.
 have[EpochClear SlotControl]:=Guard before response steps Born Path Normal Accepted Entry.
 have ActualResponse:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have[credit[e[id[ri[Cache[REntry[RToken[RRecorded[Origin Context]]]]]]]]]:=NutProof.EXMemoryAcceptedEpochContext.EXMemoryAcceptedEpochContext.accepted_receipt_owned_context_or_epoch_trap
  NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
  Initialize Along ActualResponse Accepted Normal.
 rewrite Entry in REntry. injection REntry as Same. subst e.
 rewrite Token in RToken. injection RToken as Same. subst id.
 destruct Context as[[EX[WBEmpty[State[TrapClear[Reset RawReset]]]]]|Trap].
 2:{ exfalso. apply EpochClear.
     have Eta:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)=response by destruct response;reflexivity.
     rewrite Eta in Trap. exact Trap. }
 have Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token.
 have ResponseCycle:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have ResponseAge:Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)by lia.
 have Map:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.ancestor_preserves_older_issue NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current owner Path ResponseAge.
 have RecordedResponse:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response owner=Some issue by rewrite -Map.
 have SameIssue:ri=issue by congruence. subst ri.
 have Function:=LoadNarrowResponseFunction.LoadNarrowResponseFunction.same_owner_response_function kind NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
  owner issue Initialize Along ActualResponse EX RecordedResponse PacketFunction.
 have Partial:=LoadNarrowFunctionPartial.LoadNarrowFunctionPartial.actual_narrow_function_is_partial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)kind Function.
 have[Fresh|[slot[rest[Steps[Link Tail]]]]]:=NutProof.LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.birth_outgoing NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
 - destruct Fresh as[Zero Same]. subst current. rewrite WBEmpty in WB. discriminate WB.
 - have[e[id[ri[SameEntry[SameToken[SameRecorded[SourceEX[SourceWB[Incomplete[NextEX[NextWB[NextEntry[NextMode NextPartial]]]]]]]]]]]]]:=NutProof.LoadPartialEpochPointHold.LoadPartialEpochPointHold.actual_partial_point_hold choices inputs initial response slot Initialize Along Link Accepted Normal Partial EpochClear.
   rewrite Entry in SameEntry. injection SameEntry as Same. subst e. rewrite Token in SameToken. injection SameToken as Same. subst id.
   have[FreshSlot|[writeback[last[Rest[WBLink TailWB]]]]]:=NutProof.LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.birth_outgoing NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest slot current Tail.
   + destruct FreshSlot as[Zero Same]. subst current. rewrite NextWB in WB. discriminate WB.
   + have[SlotTrap SlotReset]:=SlotControl slot Link.
     have[SlotConsume ProducedWB]:=NutProof.LoadPartialSlotPointConsume.LoadPartialSlotPointConsume.actual_partial_point_consumes choices inputs initial response slot writeback captured owner Initialize Along Link WBLink NextEntry Token NextEX Incomplete NextMode NextPartial SlotReset.
     have SlotCycle:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link.
     have SlotMap:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_preserves_older_issue NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot owner Link ResponseAge.
     have SlotRecorded:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices slot owner=Some issue by rewrite SlotMap RecordedResponse.
     have[DConsume[Data[WEN RD]]]:=NutProof.LoadNarrowPartialSlotEffects.LoadNarrowPartialSlotEffects.actual_partial_slot_effects choices inputs initial response slot writeback captured owner issue kind Initialize Along Link WBLink NextEntry Token NextEX SlotRecorded PacketWEN PacketFunction
      (ltac:(rewrite Incomplete;reflexivity))NextMode SlotTrap SlotReset.
     have WrittenExecution:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback WBLink.
     have WrittenOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)writeback WrittenExecution.
     have[Zero SameWB]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)last writeback current owner TailWB WrittenOrigin ProducedWB WB.
     have Stores:store writeback=store current:=f_equal(@store choices)SameWB.
     change(Store.acc 8025%num(store writeback)=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind
      (NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 44957%num(store response))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(store response)))))in Data.
     change(Store.acc 8029%num(store writeback)=[::true])in WEN.
     change(Store.acc 8027%num(store writeback)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 8332%num issue))in RD.
     rewrite Stores in Data,WEN,RD.
     have Trace:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
      (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)
      (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)ActualResponse.
     have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ Trace captured Entry.
     have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace captured Entry.
     have NoTrap:is_zero(Store.acc 42680%num(store response))=true by rewrite TrapClear.
     have[Flush More]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.owner_context
      NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
      (firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)captured owner Initialize Along Trace NoTrap Entry Token EX WBEmpty.
     have[_[_[_[_[_[AddressSame Other]]]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment
      NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
      (firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)captured owner Initialize Along Trace Witness Reached Token EX Flush.
     have CapturedLow:low 3(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=low 3(Store.acc 44957%num(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)).
     { destruct Witness as[old[ins[st[tok[orig[view[Hist[Same[Tok RestWitness]]]]]]]]].
       unfold NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address. rewrite Same(MemoryReceiptDoubleCapturedAlignment.MemoryReceiptDoubleCapturedAlignment.actual_captured_address_low3 view). reflexivity. }
     have Low:low 3(Store.acc 44957%num(store response))=low 3(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)by rewrite CapturedLow AddressSame.
     have RawPayload:=link_payload choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born Accepted.
     rewrite -RawPayload -Payload in Data. unfold NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift in Data|-*. rewrite Low in Data.
     rewrite PacketRD(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 11 7 _)) -RefRD in RD.
     exact(conj Data(conj WEN RD)).
Qed.
End LoadSynchronizedNarrowEffects.
Print Assumptions LoadSynchronizedNarrowEffects.actual_narrow_effects.
