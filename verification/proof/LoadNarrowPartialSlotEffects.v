From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadNarrowLatchedResponseFormat LoadNarrowResponseFunction LoadNarrowFunctionPartial LoadSynchronizedLDWriteSelection LoadSynchronizedHeadWBMerge LoadAcceptedNonAtomicControls LoadAcceptedWBAncestorMerge EXMemoryNormalPendingOwnerMinimalWait EXMemoryPendingCompletedControlStep EXWriteEnableHistory EXDestinationHistory LSURawWriteIntent DUTPageFaultExceptionBindings DUTPageFaultSources.
Module LoadNarrowPartialSlotEffects.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module E:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module D:=DUTLoadResultRoute.DUTLoadResultRoute.
Module Merge:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.
Module Write:=LoadSynchronizedLDWriteSelection.LoadSynchronizedLDWriteSelection.
Module Ref:=ReferenceLDDataShape.ReferenceLDDataShape.
Definition store {choices}(p:P.point choices):=A.lane_store(P.actual choices p).
Lemma link_latched_format choices initial whole response slot kind:
 P.link Q.LoadQueue choices initial whole response slot ->
 Store.acc 44954%num(store slot)=from_nat 7(K.code kind) ->
 Store.acc 45303%num(store slot)=N.calculate kind
  (Ref.read_shift(Store.acc 44957%num(store response))(C.fit(Fuint 64)(Store.acc 1064%num(store response)))).
Proof.
 move=>Link Function. destruct Link as[k older i0 s0 i1 s1 tok origin captured labels cache query output v0 v1 Actual Prefix History].
 cbn[P.point_of P.actual store]in Function|-*.
 exact(LoadNarrowLatchedResponseFormat.LoadNarrowLatchedResponseFormat.actual_latched_format choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 kind Function).
Qed.
Theorem actual_partial_slot_effects choices inputs initial response slot writeback captured owner issue kind:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback ->
 P.entry choices slot=Some captured ->J.capture_token captured=Some owner ->
 T.ex_token(P.tokens choices slot)=Some owner ->P.stores choices slot owner=Some issue ->
 Store.acc 8333%num issue=[::true] ->
 C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(K.code kind) ->
 is_zero(Store.acc 8256%num(store response))=true ->
 Store.acc 45243%num(store slot)=from_nat 2 3 ->
 is_zero(Store.acc 42680%num(store slot))=true ->
 is_zero(Store.acc 1297%num(store slot))=true ->
 Store.acc 8256%num(store slot)=[::true] /\
 Store.acc 8025%num(store writeback)=N.calculate kind
  (Ref.read_shift(Store.acc 44957%num(store response))(C.fit(Fuint 64)(Store.acc 1064%num(store response)))) /\
 Store.acc 8029%num(store writeback)=[::true] /\
 Store.acc 8027%num(store writeback)=C.fit(Fuint 5)(Store.acc 8332%num issue).
Proof.
 move=>Initialize Along Link WBLink Entry Token Slot Recorded PacketWEN PacketFunction PreviousIncomplete Mode NoTrap Reset.
 have Actual:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link.
 have History:=E.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (P.cycle choices slot)(P.previous choices slot)(P.inputs choices slot)(P.states choices slot)(P.actual choices slot)
  (P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)Actual.
 have WBEmpty:T.wb_token(P.tokens choices slot)=None.
 { rewrite(Merge.link_tokens Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link).
   unfold T.advance_tokens. cbn[T.wb_token]. rewrite PreviousIncomplete /= andbF. reflexivity. }
 have[Flush[PageFault[FU[LoadMis StoreMis]]]]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.owner_context
  Q.LoadQueue choices inputs initial(P.cycle choices slot)(P.states choices slot)(P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)
  (F.Cycle(P.cycle choices slot))(P.previous choices slot)(P.inputs choices slot)(P.actual choices slot)captured owner Initialize Along History NoTrap Entry Token Slot WBEmpty.
 have Function:=LoadNarrowResponseFunction.LoadNarrowResponseFunction.same_owner_response_function kind Q.LoadQueue choices inputs initial
  (P.cycle choices slot)(P.previous choices slot)(P.inputs choices slot)(P.states choices slot)(P.actual choices slot)(P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)
  owner issue Initialize Along Actual Slot Recorded PacketFunction.
 have Partial:=LoadNarrowFunctionPartial.LoadNarrowFunctionPartial.actual_narrow_function_is_partial(P.actual choices slot)kind Function.
 have Complete:=DUTLSExecPartialCompletion.DUTLSExecPartialCompletion.partial_slot_completes(P.actual choices slot)Mode Partial.
 have Prefix:E.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.states choices slot).
 { destruct Actual;assumption. }
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have[Consume NextWB]:=EXMemoryPendingCompletedControlStep.EXMemoryPendingCompletedControlStep.owned_completed_response
  Q.LoadQueue choices inputs initial sample samples future(P.cycle choices slot)(P.states choices slot)(P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)
  (F.Cycle(P.cycle choices slot))(P.previous choices slot)(P.inputs choices slot)(P.actual choices slot)captured owner Whole Initialize Along Run History Entry Token Slot WBEmpty Complete.
 have Origin:=LoadAcceptedWBAncestorMerge.LoadAcceptedWBAncestorMerge.execution_origin Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot
  (PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link).
 have RawWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices(P.cycle choices slot)(P.states choices slot)(P.tokens choices slot)(P.stores choices slot)
  Origin(V.view_state(P.actual choices slot))(V.view_root(P.actual choices slot))owner Slot.
 have Destination:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices(P.cycle choices slot)(P.states choices slot)(P.tokens choices slot)(P.stores choices slot)
  Origin(V.view_state(P.actual choices slot))(V.view_root(P.actual choices slot))owner Slot.
 rewrite Recorded in RawWEN,Destination. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in RawWEN,Destination.
 rewrite PacketWEN in RawWEN.
 have InnerPF:=DUTLSURequestProperties.DUTLSURequestProperties.page_fault_zero(P.actual choices slot)PageFault.
 have Alias:=A.lane_reference_connection(P.actual choices slot)44973%num 45249%num 1
  ltac:(apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto)
  (DUTPageFaultSources.DUTPageFaultSources.field_type(P.actual choices slot)44973%num erefl).
 have ClearPF:Store.acc 44973%num(store slot)=[::false]by rewrite Alias InnerPF.
 have Enabled:=LSURawWriteIntent.LSURawWriteIntent.lsu_raw_write_clear(P.actual choices slot)FU RawWEN StoreMis LoadMis ClearPF.
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (P.cycle choices slot)(P.states choices slot)(P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)
  (F.Cycle(P.cycle choices slot))(P.previous choices slot)(P.inputs choices slot)(P.actual choices slot)History.
 have[_[_ WBFlush]]:=PipelineEmptyWBTokenNoFlush.PipelineEmptyWBTokenNoFlush.no_wb_token_no_flush(P.actual choices slot)(P.tokens choices slot)Valid WBEmpty.
 have[WEN RD]:=Write.actual_link_write_controls Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback issue WBLink Consume Reset Enabled Destination WBFlush.
 have[NoSC NoAtomic]:=LoadAcceptedNonAtomicControls.LoadAcceptedNonAtomicControls.execution_controls Q.LoadQueue choices inputs initial
  (P.cycle choices slot)(P.previous choices slot)(P.inputs choices slot)(P.states choices slot)(P.actual choices slot)(P.tokens choices slot)(P.stores choices slot)(P.entry choices slot)(P.labels choices slot)(P.cache choices slot)(P.query choices slot)(P.output choices slot)
  Initialize Along(PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot Link).
 have Data:=Merge.link_fu1_data Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot writeback WBLink Consume FU.
 unfold D.selected_data in Data. rewrite NoSC NoAtomic Partial in Data.
 rewrite(link_latched_format choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot kind Link Function)in Data.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _(N.calculate_size kind _))in Data.
 exact(conj Consume(conj Data(conj WEN RD))).
Qed.
End LoadNarrowPartialSlotEffects.
Print Assumptions LoadNarrowPartialSlotEffects.actual_partial_slot_effects.
