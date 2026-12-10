From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFLedgerPhysicalHolds RFIssuePendingReplay RFIssuePendingOperandValues DUTPhysicalWriteOrigin.
Module RFLedgerPhysicalCollapse.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma fit_apply p e old:
 LoCircuit.LoCircuit.fit(Fuint 64)(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p e old)=RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p e old.
Proof.
 unfold RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect.
 destruct(is_zero(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p)(event_store e)));last reflexivity.
 destruct(is_zero(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p)(event_store e)));first exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 64 old).
 destruct(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p)(event_store e)==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p));exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 64 _).
Qed.
Lemma fit_replay p events:
 LoCircuit.LoCircuit.fit(Fuint 64)(RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p events)=RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p events.
Proof. destruct events as[|e rest];first reflexivity. exact(fit_apply p e _). Qed.
Theorem empty_late_physical_prefix choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) p:
 List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 forall newer prefix boundary earlier,
 events=prefix++newer++boundary::earlier ->
 List.Forall(fun e=>event_owner e=None)newer ->
 List.Forall(fun e=>is_zero(Store.acc 1297%num(event_store e))=true)(newer++[::boundary]) ->
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p(behead(newer++boundary::earlier))=RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p earlier.
Proof.
 intro Member. induction newer as[|a rest IH];intros prefix boundary earlier Events Empty Reset;first reflexivity.
 inversion Empty as[|a0 rest0 Owner EmptyRest];subst a0 rest0.
 inversion Reset as[|a0 rest0 ResetA ResetRest];subst a0 rest0.
 destruct rest as[|b tail].
 - inversion ResetRest as[|b0 rest0 ResetBoundary ResetNil];subst b0 rest0.
   have Adjacent:events=prefix++a::boundary::earlier by exact Events.
   have Hold:=RFLedgerPhysicalHolds.RFLedgerPhysicalHolds.adjacent_physical_hold choices k states tokens stores events History prefix a boundary earlier p (RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p earlier)Adjacent Owner ResetBoundary Member.
   change(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p boundary(RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p earlier)=RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p earlier).
   rewrite Hold. exact(fit_replay p earlier).
 - inversion ResetRest as[|b0 rest0 ResetB ResetTail];subst b0 rest0.
   have Adjacent:events=prefix++a::b::(tail++boundary::earlier) by exact Events.
   have Hold:=RFLedgerPhysicalHolds.RFLedgerPhysicalHolds.adjacent_physical_hold choices k states tokens stores events History prefix a b(tail++boundary::earlier)p(RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p(tail++boundary::earlier))Adjacent Owner ResetB Member.
   change(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p b(RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p(tail++boundary::earlier))=RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p earlier).
   rewrite Hold fit_replay.
   apply(IH(prefix++[::a])boundary earlier).
   + by rewrite -catA.
   + exact EmptyRest.
   + exact ResetRest.
Qed.
Print Assumptions empty_late_physical_prefix.
Definition window_controls issue first :=
 is_zero(Store.acc 8144%num issue)=true /\ is_zero(Store.acc 8144%num(event_store first))=true /\
 (forall index,is_zero(Store.acc 8029%num issue)=false ->Store.acc 8027%num issue=from_nat 5 index ->ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer issue 7568%num 7476%num 7474%num index) /\
 (forall index,is_zero(Store.acc 8029%num(event_store first))=false ->Store.acc 8027%num(event_store first)=from_nat 5 index ->ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer issue 7680%num 7588%num 7586%num index).
Definition selected_effects issue first :=
 window_controls issue first /\
 RFIssuePendingOperandValues.RFIssuePendingOperandValues.operand_values issue first /\
 (forall right,Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)issue=[::true] ->
 Store.acc 8029%num issue=[::true] /\ Store.acc 8027%num issue=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)issue) /\
 (forall right,Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue=[::true] ->Store.acc 7967%num issue=from_nat 3 0 ->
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
   - intros right Selected ALU. exact(RFIssuePendingALUForwardEffect.RFIssuePendingALUForwardEffect.window_alu_forward choices k states tokens stores events Ledger owner issue_store past_tokens newer earlier second first right Present Events Selected ALU). }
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
 have Collapse:=empty_late_physical_prefix choices k states tokens stores events Ledger p Member newer [::] second(first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier)Events EmptyOnly Resets.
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
End RFLedgerPhysicalCollapse.
