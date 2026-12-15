From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFLedgerPhysicalFullCollapse RFIssuePendingLedger.
Module RFLedgerPhysicalDirectBefore.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Import RFLedgerPhysicalFullCollapse.RFLedgerPhysicalFullCollapse.



Theorem physical_tail_on_ledger choices k states tokens stores events
 (Ledger:ledger_history choices k states tokens stores events)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue_store older inputs past_states past_tokens past_stores earlier first second
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs past_states),
 stores owner=Some issue_store /\
 ledger_history choices owner past_states past_tokens past_stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 event_cycle first=owner.+1 /\event_cycle second=owner.+2 /\
 event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token past_tokens /\event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token past_tokens /\
 selected_effects issue_store first /\
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.replay p(behead events)=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first
 (RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p
 (LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens))
 (Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)issue_store)).
Proof.
 move=>Slot.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k states tokens stores events Ledger.
 have[issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have[older[inputs[past_states[past_tokens[past_stores[newer[earlier[second[first[view[Past[Same[Events[C1[C2[S1[S2[Preserve Empty]]]]]]]]]]]]]]]]]]:=RFIssuePendingLedger.RFIssuePendingLedger.checker_pending_window choices k states tokens stores events Ledger owner issue_store Slot At.
 exists issue_store,older,inputs,past_states,past_tokens,past_stores,earlier,first,second,view.
 split;first exact At. split;first exact Past. split;first exact Same. split;first exact C1. split;first exact C2. split;first exact S1. split;first exact S2.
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
Print Assumptions physical_tail_on_ledger.
(* The before view is provided by the caller's actual ledger edge.  It is
   never selected by an independent existential history reconstruction. *)
Theorem recorded_operands_before choices cycle older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices cycle s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 exists issue_store,
 EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue_store /\
 forall right p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue_store=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.kind right)issue_store=[::false] ->
 Store.acc(RFIssuePreviousBankOperands.RFIssuePreviousBankOperands.operand right)issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 move=>Evaluate Slot.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have[issue_store[issue_older[issue_inputs[issue_states[issue_tokens[issue_stores[earlier[first[second[issue_view[At[IssuePast[Same[C1[C2[S1[S2[Selected Tail]]]]]]]]]]]]]]]]]]:=physical_tail_on_ledger choices cycle.+1 s1 _ _ _ Later owner Slot.
 have Banks:forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first
 (RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)issue_store)).
 { move=>p Member.
   have[state[Root Bank]]:=RFLedgerPhysicalValues.RFLedgerPhysicalValues.ledger_bank p choices cycle s0 tokens stores events Member Ledger.
   have SameState:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state before.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root before. rewrite Root in Other. exact(Some_inj Other). }
   subst state. rewrite Bank. exact(Tail p Member). }
 have[Controls[Operands More]]:=Selected.
 destruct Operands as[ex1[wb1[ex2[wb2[Flags[Writer1[Writer2[Left Right]]]]]]]].
 have[E1[W1[E2 W2]]]:=Flags.
 exists issue_store. split;first exact At.
 intros right p Member Index Kind. destruct right.
 - have Value:=actual_selected_value issue_view(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))first p true ex2 wb2 Same Member Selected Writer2 Index E2 W2.
   change(Store.acc 8102%num issue_store=[::false])in Kind.
   change(Store.acc 8325%num issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)). rewrite(Right Kind)Value. symmetry;exact(Banks p Member).
 - have Value:=actual_selected_value issue_view(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))first p false ex1 wb1 Same Member Selected Writer1 Index E1 W1.
   change(Store.acc 8103%num issue_store=[::false])in Kind.
   change(Store.acc 8326%num issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)). rewrite(Left Kind)Value. symmetry;exact(Banks p Member).
Qed.
Print Assumptions recorded_operands_before.
End RFLedgerPhysicalDirectBefore.
