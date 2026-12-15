From Coq Require Import List ZArith PeanoNat Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require CompressedLoadSynchronizedPacket CompressedLoadResponseFunction LoadDepartedBirthTimestamp LoadSynchronizedNarrowPacket LoadPartialEpochPointHold LoadPartialSlotPointConsume LoadNarrowPartialSlotEffects LoadNarrowResponseFunction LoadNarrowFunctionPartial LoadAcceptedRawResponse EXMemoryAcceptedEpochContext EXMemoryPendingOwnerEpochTrap MemoryReceiptDoubleCapturedAlignment LoadSelectedNarrowRecordedInstruction ReferenceNarrowLoadOperandSum MemoryReceiptNarrowFunction LoadNarrowWriteSelection DUTLoadFormatGuards LoadSynchronizedLDWriteSelection LoadRetainedOwnerPreviousIncomplete LoadRecordedWritebackFields LoadLDResponseFunction.
From NutProof Require IMCExceptionPartialSlot.
Module IMCExceptionPartialCompressed.

Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.

Definition owner_epoch choices inputs initial(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured:Prop:=
 forall before response steps,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured ->
 ~EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.current_epoch_trap MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response.
Lemma link_payload choices initial whole before response:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before response ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true ->
 LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(store response)).
Proof.
 move=>Link Accepted. destruct Link as[k older i0 s0 i1 s1 tok origin captured labels cache query output v0 v1 E Prefix History].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual store]in Accepted|-*.
 have AcceptedWord:is_zero(Store.acc 9358%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
 { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
   change(lsb(Store.acc 9358%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true)in Accepted. exact Accepted. }
 exact(proj1(LoadAcceptedRawResponse.LoadAcceptedRawResponse.accepted_payload choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 AcceptedWord)).
Qed.
Theorem actual_word_effects op choices inputs initial current captured value tail next_inputs next_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs next_states)events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current((Some captured,value)::tail) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1)1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)next_inputs false=Some next_states ->
 CompressedLoadResponseFunction.CompressedLoadResponseFunction.signed_word op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 ~~is_zero (Store.acc 41924%num (store current))=false ->
 owner_epoch choices inputs initial current captured ->
 Store.acc 8025%num(store current)=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)value) /\
 Store.acc 8029%num(store current)=[::true] /\Store.acc 8027%num(store current)=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Initialize Along Execution Ledger Evaluate Word Selected Token WB Startup Quiet Guard.
 have Load:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false by destruct op;try discriminate Word;reflexivity.
 have Code:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.function op=DUTLoadFormatGuards.DUTLoadFormatGuards.code DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord by destruct op;try discriminate Word;reflexivity.
 have[issue[Recorded[PacketFunction[PacketRD[PacketWEN RefRD]]]]]:=CompressedLoadSynchronizedPacket.CompressedLoadSynchronizedPacket.selected_head_issue op choices inputs initial current captured value tail next_inputs next_states after events owner Initialize Along Execution Ledger Evaluate Load Selected Token WB.
 rewrite Code in PacketFunction.
 have Births:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.actual_completed_births choices inputs initial current((Some captured,value)::tail)Initialize Along Execution.
 have Birth:=List.Forall_inv Births.
 destruct Birth as[before[response[steps[Born[Path[Normal[Accepted[Label[Payload Completion]]]]]]]]].
 change(Some captured=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)in Label. have Entry:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured:=esym Label.
 change(value=LoadDataQueueContents.LoadDataQueueContents.payload(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))in Payload.
 have EpochClear:=Guard before response steps Born Path Normal Accepted Entry.
 have ActualResponse:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have[credit[e[id[ri[Cache[REntry[RToken[RRecorded[Origin Context]]]]]]]]]:=EXMemoryAcceptedEpochContext.EXMemoryAcceptedEpochContext.accepted_receipt_owned_context_or_epoch_trap
  MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
  Initialize Along ActualResponse Accepted Normal.
 rewrite Entry in REntry. injection REntry as Same. subst e.
 rewrite Token in RToken. injection RToken as Same. subst id.
 destruct Context as[[EX[WBEmpty[State[TrapClear[Reset RawReset]]]]]|Trap].
 2:{ exfalso. apply EpochClear.
     have Eta:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)=response by destruct response;reflexivity.
     rewrite Eta in Trap. exact Trap. }
 have Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token.
 have ResponseCycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have ResponseAge:Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)by lia.
 have Map:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.ancestor_preserves_older_issue MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current owner Path ResponseAge.
 have RecordedResponse:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response owner=Some issue by rewrite -Map.
 have SameIssue:ri=issue by congruence. subst ri.
 have Function:=LoadNarrowResponseFunction.LoadNarrowResponseFunction.same_owner_response_function DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
  owner issue Initialize Along ActualResponse EX RecordedResponse PacketFunction.
 have Partial:=LoadNarrowFunctionPartial.LoadNarrowFunctionPartial.actual_narrow_function_is_partial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord Function.
 have[Fresh|[slot[rest[Steps[Link Tail]]]]]:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.birth_outgoing MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
 - destruct Fresh as[Zero Same]. subst current. rewrite WBEmpty in WB. discriminate WB.
 - have[e[id[ri[SameEntry[SameToken[SameRecorded[SourceEX[SourceWB[Incomplete[NextEX[NextWB[NextEntry[NextMode NextPartial]]]]]]]]]]]]]:=LoadPartialEpochPointHold.LoadPartialEpochPointHold.actual_partial_point_hold choices inputs initial response slot Initialize Along Link Accepted Normal Partial EpochClear.
   rewrite Entry in SameEntry. injection SameEntry as Same. subst e. rewrite Token in SameToken. injection SameToken as Same. subst id.
   have[FreshSlot|[writeback[last[Rest[WBLink TailWB]]]]]:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.birth_outgoing MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest slot current Tail.
   + destruct FreshSlot as[Zero Same]. subst current. rewrite NextWB in WB. discriminate WB.
   + have SlotReset:=IMCExceptionPartialSlot.IMCExceptionPartialSlot.after_reset _ _ _ _ _ _ Startup Link.
     have[SlotConsume ProducedWB]:=LoadPartialSlotPointConsume.LoadPartialSlotPointConsume.actual_partial_point_consumes choices inputs initial response slot writeback captured owner Initialize Along Link WBLink NextEntry Token NextEX Incomplete NextMode NextPartial SlotReset.
     have SlotCycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link.
     have SlotMap:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_preserves_older_issue MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot owner Link ResponseAge.
     have SlotRecorded:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices slot owner=Some issue by rewrite SlotMap RecordedResponse.
     have WrittenExecution:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback WBLink.
     have WrittenOrigin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)writeback WrittenExecution.
     have[Zero SameWB]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)last writeback current owner TailWB WrittenOrigin ProducedWB WB.
     have Stores:store writeback=store current:=f_equal(@store choices)SameWB.
     (* The produced WB is exactly the observed one, including the delayed event bit. *)
     have SlotTrap:=IMCExceptionPartialSlot.IMCExceptionPartialSlot.before_wb _ _ _ _ _ current WBLink Stores SlotReset Quiet.
     have[DConsume[Data[WEN RD]]]:=LoadNarrowPartialSlotEffects.LoadNarrowPartialSlotEffects.actual_partial_slot_effects choices inputs initial response slot writeback captured owner issue DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord Initialize Along Link WBLink NextEntry Token NextEX SlotRecorded PacketWEN PacketFunction
      (ltac:(rewrite Incomplete;reflexivity))NextMode SlotTrap SlotReset.
     change(Store.acc 8025%num(store writeback)=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord
      (ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 44957%num(store response))(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(store response)))))in Data.
     change(Store.acc 8029%num(store writeback)=[::true])in WEN.
     change(Store.acc 8027%num(store writeback)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 8332%num issue))in RD.
     rewrite Stores in Data,WEN,RD.
     have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
      (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)
      (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)ActualResponse.
     have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ Trace captured Entry.
     have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace captured Entry.
     have NoTrap:is_zero(Store.acc 42680%num(store response))=true by rewrite TrapClear.
     have[Flush More]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.owner_context
      MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
      (LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)captured owner Initialize Along Trace NoTrap Entry Token EX WBEmpty.
     have[_[_[_[_[_[AddressSame Other]]]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment
      MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices response)
      (LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices response)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)captured owner Initialize Along Trace Witness Reached Token EX Flush.
     have CapturedLow:low 3(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=low 3(Store.acc 44957%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)).
     { destruct Witness as[old[ins[st[tok[orig[view[Hist[Same[Tok RestWitness]]]]]]]]].
       unfold DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address. rewrite Same(MemoryReceiptDoubleCapturedAlignment.MemoryReceiptDoubleCapturedAlignment.actual_captured_address_low3 view). reflexivity. }
     have Low:low 3(Store.acc 44957%num(store response))=low 3(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)by rewrite CapturedLow AddressSame.
     have RawPayload:=link_payload choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born Accepted.
     rewrite -RawPayload -Payload in Data. unfold ReferenceLDDataShape.ReferenceLDDataShape.read_shift in Data|-*. rewrite Low in Data.
     rewrite PacketRD(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination_size op _)) -RefRD in RD.
     exact(conj Data(conj WEN RD)).
Qed.
End IMCExceptionPartialCompressed.

