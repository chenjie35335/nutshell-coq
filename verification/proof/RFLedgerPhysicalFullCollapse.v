From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFLedgerPhysicalCollapse RFPendingOperandBankValue RFIssuePreviousBankOperands RFIssuePendingEXForwardEffect RFLedgerPhysicalHolds RFIssuePendingReplay RFIssuePendingOperandValues DUTPhysicalWriteOrigin.
Module RFLedgerPhysicalFullCollapse.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition selected_effects issue first :=
 RFLedgerPhysicalCollapse.RFLedgerPhysicalCollapse.window_controls issue first /\
 RFIssuePendingOperandValues.RFIssuePendingOperandValues.operand_values issue first /\
 (forall right,Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)issue=[::true] ->
 Store.acc 8029%num issue=[::true] /\ Store.acc 8027%num issue=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)issue) /\
 (forall right,Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue=[::true] ->
 Store.acc 8025%num(event_store first)=Store.acc 8017%num issue /\
 Store.acc 8027%num(event_store first)=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)issue /\
 Store.acc 8029%num(event_store first)=[::true]).
Theorem same_issue_physical_tail choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists events issue_store older inputs past_states past_tokens past_stores earlier first second
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs past_states),
 ledger_history choices k states tokens stores events /\ stores owner=Some issue_store /\
 ledger_history choices owner past_states past_tokens past_stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 event_cycle first=owner.+1 /\event_cycle second=owner.+2 /\
 event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token past_tokens /\
 event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token past_tokens /\
 selected_effects issue_store first /\
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p(behead events)=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first
 (RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p
 (LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens))
 (Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)issue_store)).
Proof.
 intro Slot.
 have Result:=RFIssuePendingReplay.RFIssuePendingReplay.same_issue_pending_replay choices k states tokens stores History owner Slot.
 destruct Result as[state Result].
 destruct Result as[events Result].
 destruct Result as[issue_store Result].
 destruct Result as[older Result].
 destruct Result as[inputs Result].
 destruct Result as[past_states Result].
 destruct Result as[past_tokens Result].
 destruct Result as[past_stores Result].
 destruct Result as[newer Result].
 destruct Result as[earlier Result].
 destruct Result as[second Result].
 destruct Result as[first Result].
 destruct Result as[view Result].
 destruct Result as[Root Result].
 destruct Result as[Ledger Result].
 destruct Result as[At Result].
 destruct Result as[Past Result].
 destruct Result as[Same Result].
 destruct Result as[Events Result].
 destruct Result as[C1 Result].
 destruct Result as[C2 Result].
 destruct Result as[S1 Result].
 destruct Result as[S2 Result].
 destruct Result as[Preserve Result].
 destruct Result as[Empty Result].
 destruct Result as[P1 Result].
 destruct Result as[P2 Result].
 destruct Result as[R1 Result].
 destruct Result as[R2 Result].
 rename Result into Replay.
 exists events,issue_store,older,inputs,past_states,past_tokens,past_stores,earlier,first,second,view.
 split;first exact Ledger. split;first exact At. split;first exact Past. split;first exact Same. split;first exact C1. split;first exact C2. split;first exact S1. split;first exact S2.
 split.
 { have Present:EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens by right;right;exact Slot.
   split.
   { have Adjacent:events=(newer++[::second])++first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
     have Edge:=RFReferenceLedgerEdges.RFReferenceLedgerEdges.adjacent_views choices k states tokens stores events Ledger(newer++[::second])first _ earlier Adjacent.
     destruct Edge as[edge_cycle[edge_older[edge_inputs0[edge_states0[edge_inputs1[edge_states1[edge_tokens[edge_stores[edge_before[edge_after[EdgeCycle0[EdgeCycle1[EdgeStore0[EdgeStore1[EdgePast[EdgeTokens EdgeAfter]]]]]]]]]]]]]]]].
     cbn[event_store]in EdgeStore0.
     have Prefix:events=(newer++[::second;first])++LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
     have Fresh:=RFReferenceTokenLedger.RFReferenceTokenLedger.surviving_event_suffix choices k states tokens stores events Ledger owner Present(newer++[::second;first]) _ earlier Prefix(Nat.le_refl owner).
     cbn[event_cycle event_store]in Fresh.
     rewrite -(RFReferenceTokenLedger.RFReferenceTokenLedger.ledger_tokens choices owner past_states past_tokens past_stores earlier Past)in Fresh.
     have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices owner past_states past_tokens past_stores earlier Past.
     have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices owner past_states past_tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner past_states past_tokens past_stores Origin).
     have [IssueReset _]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.fresh_present owner issue_store past_tokens last Order Fresh.
     have FirstMember:List.In first events by rewrite Events;apply List.in_or_app;right;right;left;reflexivity.
     have FirstAge:Nat.lt owner(event_cycle first)by rewrite C1;lia.
     have FirstReset:=RFReferenceTokenLedger.RFReferenceTokenLedger.surviving_events_reset_clear choices k states tokens stores events Ledger owner Present first FirstMember FirstAge.
     have [BeforeReset _]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ edge_before.
     have [AfterReset _]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ edge_after.
     split;first by rewrite EdgeStore0 BeforeReset -EdgeStore0.
     split;first by rewrite EdgeStore1 AfterReset -EdgeStore1.
     split.
     - move=>index Write Destination. rewrite EdgeStore0 in Write Destination |- *.
       exact(DUTPhysicalWriteOrigin.DUTPhysicalWriteOrigin.write_resident edge_before index(DUTPhysicalWriteOrigin.DUTPhysicalWriteOrigin.nonzero_write edge_before Write)Destination).
     - move=>index Write Destination. rewrite EdgeStore1 in Write Destination. rewrite EdgeStore0.
       exact(DUTPhysicalWriteOrigin.DUTPhysicalWriteOrigin.next_write_resident choices _ _ _ _ _ _ _ edge_before edge_after index(DUTPhysicalWriteOrigin.DUTPhysicalWriteOrigin.nonzero_write edge_after Write)Destination). }
   have ExData:forall right,Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue_store=[::true] ->Store.acc 8025%num(event_store first)=Store.acc 8017%num issue_store.
   { intros right Selected. exact(RFIssueSelectedForwardLedger.RFIssueSelectedForwardLedger.window_ex_forward choices k states tokens stores events Ledger owner issue_store past_tokens newer earlier second first right Present Events Selected). }
   split;first exact(RFIssuePendingOperandValues.RFIssuePendingOperandValues.recorded_operand_values choices k states tokens stores History owner issue_store first At ExData). split.
   - intros right Selected. rewrite Same in Selected. have [Write Destination]:=DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.wb_selected_ports view right Selected.
     rewrite Same. split;first exact Write. symmetry;exact Destination.
   - intros right Selected. exact(RFIssuePendingEXForwardEffect.RFIssuePendingEXForwardEffect.window_ex_forward choices k states tokens stores events Ledger owner issue_store past_tokens newer earlier second first right Present Events Selected). }
 intros p Member.
 have Present:EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens by right;right;exact Slot.
 have SecondMember:List.In second events by rewrite Events;apply List.in_or_app;right;left;reflexivity.
 have SecondAge:Nat.lt owner(event_cycle second) by rewrite C2;lia.
 have SecondReset:=RFReferenceTokenLedger.RFReferenceTokenLedger.surviving_events_reset_clear choices k states tokens stores events Ledger owner Present second SecondMember SecondAge.
 have EmptyOnly:List.Forall(fun e=>event_owner e=None)newer.
 { apply List.Forall_forall. intros e InNew. exact(proj1(proj1(List.Forall_forall _ _)Empty e InNew)). }
 have Resets:List.Forall(fun e=>is_zero(Store.acc 1297%num(event_store e))=true)(newer++[::second]).
 { apply List.Forall_app. split.
   - apply List.Forall_forall. intros e InNew. exact(proj2(proj1(List.Forall_forall _ _)Empty e InNew)).
   - constructor;first exact SecondReset. constructor. }
 have Collapse:=RFLedgerPhysicalCollapse.RFLedgerPhysicalCollapse.empty_late_physical_prefix choices k states tokens stores events Ledger p Member newer [::] second(first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier)Events EmptyOnly Resets.
 have [past_state[PastRoot Bank]]:=RFLedgerPhysicalValues.RFLedgerPhysicalValues.ledger_bank p choices owner past_states past_tokens past_stores earlier Member Past.
 have Equal:past_state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite PastRoot in Other. exact(Some_inj Other). }
 subst past_state.
 rewrite Events Collapse.
 change(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens))(RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p earlier))=RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens))(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)issue_store))).
 rewrite -Bank Same. reflexivity.
Qed.
Print Assumptions same_issue_physical_tail.
Theorem same_issue_previous_bank choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue_store issue_older issue_inputs issue_states issue_tokens issue_stores earlier first second
 (issue_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)issue_older issue_inputs issue_states)
 cycle older inputs0 states0 inputs1 past_tokens past_stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states),
 stores owner=Some issue_store /\ k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 ledger_history choices owner issue_states issue_tokens issue_stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store issue_view /\
 event_cycle first=owner.+1 /\event_cycle second=owner.+2 /\
 event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token issue_tokens /\
 event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token issue_tokens /\
 selected_effects issue_store first /\
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first
 (RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p
 (LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))
 (Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)issue_store)).
Proof.
 intro Slot.
 have [events[issue_store[issue_older[issue_inputs[issue_states[issue_tokens[issue_stores[earlier[first[second[issue_view[Ledger[At[Past[Same[C1[C2[S1[S2[Selected Tail]]]]]]]]]]]]]]]]]]]]:=same_issue_physical_tail choices k states tokens stores History owner Slot.
 destruct Ledger as[initial_inputs initial k inputs states view Initialize Evaluate|cycle older inputs0 states0 inputs1 states1 past_tokens past_stores old_events before after Ledger Evaluate];first discriminate Slot.
 exists issue_store,issue_older,issue_inputs,issue_states,issue_tokens,issue_stores,earlier,first,second,issue_view,cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after.
 split;first exact At. split;first reflexivity. split;first exact(ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle states0 past_tokens past_stores old_events Ledger).
 split;first exact Past. split;first exact Same. split;first exact C1. split;first exact C2. split;first exact S1. split;first exact S2. split;first exact Selected.
 intros p Member.
 have [state[Root Bank]]:=RFLedgerPhysicalValues.RFLedgerPhysicalValues.ledger_bank p choices cycle states0 past_tokens past_stores old_events Member Ledger.
 have Equal:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state before.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root before. rewrite Root in Other. exact(Some_inj Other). }
 subst state. rewrite Bank. exact(Tail p Member).
Qed.
Print Assumptions same_issue_previous_bank.


Theorem selected_value p issue_event first right ex wb:
 List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 0<ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 selected_effects(event_store issue_event)first ->
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer(event_store issue_event)right ex wb ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(event_store issue_event)=from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value right(event_store issue_event)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event)) ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)(event_store issue_event)=[::ex] ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)(event_store issue_event)=[::wb] ->
 RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value ex wb right(event_store issue_event)first=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first
 (RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p issue_event(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event))).
Proof.
 move=>Member Positive [Controls[Operands[WB ALU]]] Selected Index Encoding Bank EXFlag WBFlag.
 destruct Controls as[Reset0[Reset1[OriginWB OriginEX]]].
 destruct ex.
 - have[Data[Destination Write]]:=ALU right EXFlag.
   rewrite Encoding in Destination.
   rewrite(RFPendingOperandBankValue.RFPendingOperandBankValue.write_value p first _ Member Reset1 Write Destination).
   unfold RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
 - destruct wb.
   + change(ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7568%num 7476%num 7474%num(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)) /\ ~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7680%num 7588%num 7586%num(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)))in Selected.
     rewrite Index in Selected. destruct Selected as[_ AbsentEX].
     have[Write Destination]:=WB right WBFlag. rewrite Encoding in Destination.
     rewrite(RFPendingOperandBankValue.RFPendingOperandBankValue.no_writer_hold p first _ _ Member Reset1 OriginEX AbsentEX)(RFPendingOperandBankValue.RFPendingOperandBankValue.write_value p issue_event _ Member Reset0 Write Destination)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
     unfold RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
   + change(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)=0 \/ ~EXIssueWriterExclusion.EXIssueWriterExclusion.resident_pipeline_writer(event_store issue_event)(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)))in Selected.
     rewrite Index in Selected. destruct Selected as[Zero|Absent];first by rewrite Zero in Positive.
     have NoEX:~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7680%num 7588%num 7586%num(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) by intro Writer;apply Absent;left;exact Writer.
     have NoWB:~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer(event_store issue_event)7568%num 7476%num 7474%num(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) by intro Writer;apply Absent;right;exact Writer.
     rewrite(RFPendingOperandBankValue.RFPendingOperandBankValue.no_writer_hold p first _ _ Member Reset1 OriginEX NoEX)(RFPendingOperandBankValue.RFPendingOperandBankValue.no_writer_hold p issue_event _ _ Member Reset0 OriginWB NoWB)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
     unfold RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value. rewrite Bank.
     rewrite -ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions selected_value.

Lemma actual_selected_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)issue_event first p right ex wb:
 event_store issue_event=ActualRegisterLane.ActualRegisterLane.lane_store view ->
 List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 selected_effects(event_store issue_event)first ->
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer(event_store issue_event)right ex wb ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)(event_store issue_event)=[::ex] ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)(event_store issue_event)=[::wb] ->
 RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value ex wb right(event_store issue_event)first=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p issue_event(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event))).
Proof.
 move=>Same Member Selected Writer Index EX WB.
 have[Positive Register]:=RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.lane_info p Member.
 have[_ Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.source_member right).
 rewrite -Same in Encoding.
 change(from_nat 5(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event))=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(event_store issue_event))in Encoding.
 rewrite Index in Encoding.
 have Bank:DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value right(event_store issue_event)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event)).
 { unfold DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value.
   have Read:DUTRFIndexedReadCore.DUTRFIndexedReadCore.read_index right=ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right by destruct right;reflexivity.
   rewrite Read.
   change((if EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)==0 then zeros 64 else LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTRFIndexedReadCore.DUTRFIndexedReadCore.bank_register(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)))(event_store issue_event)))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event))).
   rewrite Index -Register. have Nonzero:(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==0)=false by apply/eqP;intro Zero;rewrite Zero in Positive;discriminate Positive.
   by rewrite Nonzero. }
 exact(selected_value p issue_event first right ex wb Member Positive Selected Writer Index(Logic.eq_sym Encoding)Bank EX WB).
Qed.
Theorem same_issue_previous_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue_store cycle older inputs0 states0 inputs1 past_tokens past_stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states),
 stores owner=Some issue_store /\k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 forall right p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue_store=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.kind right)issue_store=[::false] ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.operand right)issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 intro Slot.
 have Result:=same_issue_previous_bank choices k states tokens stores History owner Slot.
 destruct Result as[issue_store[issue_older[issue_inputs[issue_states[issue_tokens[issue_stores[earlier[first[second[issue_view[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past[IssuePast[Same[C1[C2[S1[S2[Selected Banks]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 have[Controls[Operands More]]:=Selected.
 destruct Operands as[ex1[wb1[ex2[wb2[Flags[Writer1[Writer2[Left Right]]]]]]]].
 have[E1[W1[E2 W2]]]:=Flags.
 exists issue_store,cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after.
 split;first exact At. split;first exact Cycle. split;first exact Past.
 intros right p Member Index Kind. destruct right.
 - have Value:=actual_selected_value issue_view(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))first p true ex2 wb2 Same Member Selected Writer2 Index E2 W2.
   change(Store.acc 8102%num issue_store=[::false])in Kind.
   change(Store.acc 8325%num issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)). rewrite(Right Kind)Value. symmetry;exact(Banks p Member).
 - have Value:=actual_selected_value issue_view(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))first p false ex1 wb1 Same Member Selected Writer1 Index E1 W1.
   change(Store.acc 8103%num issue_store=[::false])in Kind.
   change(Store.acc 8326%num issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)). rewrite(Left Kind)Value. symmetry;exact(Banks p Member).
Qed.
Print Assumptions same_issue_previous_operands.

End RFLedgerPhysicalFullCollapse.
