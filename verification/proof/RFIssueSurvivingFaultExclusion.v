From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFIssuePendingReplay RFReferenceLedgerEdges DUTSelectedEXForwardValue DUTLSUFaultRedirect ALURawWriteIntentBindings.
Module RFIssueSurvivingFaultExclusion.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma surviving_ex_no_flush cycle owner last tokens store:
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order cycle last tokens ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 8381%num store=Store.acc 8320%num store ->
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle store tokens) ->
 is_zero(Store.acc 8381%num store)=true.
Proof.
 move=>Order EX FlushSame Present.
 have NoWB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens<>Some owner.
 { intro WB. destruct Order as[_[_[_[_[_[_[_[_[_ Earlier]]]]]]]]]. rewrite EX WB in Earlier. cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes]in Earlier. lia. }
 case Flush:(is_zero(Store.acc 8381%num store));first reflexivity.
 destruct Present as[NextEX|[NextWB|NextChecker]].
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]in NextEX.
   rewrite Flush in NextEX. destruct(is_zero(Store.acc 1297%num store));discriminate NextEX.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in NextWB.
   rewrite -FlushSame Flush andbF in NextWB. discriminate NextWB.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in NextChecker.
   destruct(is_zero(Store.acc 7922%num store));last discriminate NextChecker. exfalso;exact(NoWB NextChecker).
Qed.
Theorem window_selected_ex_no_fault choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events)owner issue_store past_tokens newer earlier second first right:
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 events=newer++second::first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier ->
 Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue_store=[::true] ->
 ~DUTLSUFaultRedirect.DUTLSUFaultRedirect.fault issue_store.
Proof.
 move=>Present Events Selected Fault.
 have Adjacent:events=(newer++[::second])++first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
 have Edge:=RFReferenceLedgerEdges.RFReferenceLedgerEdges.adjacent_views choices k states tokens stores events History(newer++[::second])first _ earlier Adjacent.
 destruct Edge as[cycle[older[inputs0[states0[inputs1[states1[tokens0[stores0[before[after[Cycle0[Cycle1[Store0[Store1[Past[EarlierTokens After]]]]]]]]]]]]]]]].
 cbn[event_cycle]in Cycle0. subst cycle. cbn[event_store]in Store0.
 have Prefix:events=(newer++[::second;first])++LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
 have Fresh:=RFReferenceTokenLedger.RFReferenceTokenLedger.surviving_event_suffix choices k states tokens stores events History owner Present(newer++[::second;first]) _ earlier Prefix(Nat.le_refl owner).
 cbn[event_cycle event_store]in Fresh. rewrite -EarlierTokens Store0 in Fresh.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices owner states0 tokens0 stores0 earlier Past.
 have[last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices owner states0 tokens0(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner states0 tokens0 stores0 Origin).
 have[Reset[Flush[Issue NewEX]]]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.fresh_present owner _ tokens0 last Order Fresh.
 have NextPresent:=RFReferenceTokenLedger.RFReferenceTokenLedger.surviving_event_suffix choices k states tokens stores events History owner Present(newer++[::second])first _ Adjacent ltac:(rewrite Cycle1;lia).
 have AfterTokens:=RFReferenceTokenLedger.RFReferenceTokenLedger.ledger_tokens choices owner.+1 states1 _ _ _ After.
 rewrite -AfterTokens Store1 Cycle1 in NextPresent.
 have AfterOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices owner.+1 states1 _ _ _ After.
 have[last1 Order1]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices owner.+1 states1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ AfterOrigin).
 have[_ FirstFlushSame]:=PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices _ _ _ _ after.
 have FirstClear:=surviving_ex_no_flush owner.+1 owner last1 _ _ Order1 NewEX FirstFlushSame NextPresent.
 rewrite Store0 in Selected Fault.
 have LiveNZ:=DUTSelectedEXForwardValue.DUTSelectedEXForwardValue.selected_live before right Selected.
 have[valid Live]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit before 8009%num 7680%num
 ltac:(apply ALURawWriteIntentBindings.ALURawWriteIntentBindings.control_equation_pending;cbn[ALURawWriteIntentBindings.ALURawWriteIntentBindings.control_equation_statements List.In];tauto)
 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto).
 have LiveTrue:Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true].
 { rewrite Live in LiveNZ. destruct valid;first exact Live. discriminate LiveNZ. }
 have FlushNZ:=EXForwardFlushEquality.EXForwardFlushEquality.surviving_capture_ex_flush_clear choices owner states0 tokens0 stores0 older inputs0 before Origin Fresh.
 have[flush FlushBit]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit before 7951%num 7950%num
 ltac:(apply ALURawWriteIntentBindings.ALURawWriteIntentBindings.control_equation_pending;cbn[ALURawWriteIntentBindings.ALURawWriteIntentBindings.control_equation_statements List.In];tauto)
 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto).
 have FlushFalse:Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false].
 { rewrite FlushBit in FlushNZ. destruct flush;last exact FlushBit. discriminate FlushNZ. }
 have Capture:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices _ _ _ _ before Issue LiveNZ.
 have[_ FlushSame]:=PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices _ _ _ _ before.
 have NoWBFlush:is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true by rewrite -FlushSame.
 have[_[NextFlush _]]:=DUTLSUFaultRedirect.DUTLSUFaultRedirect.fault_next_flush choices _ _ _ _ _ _ _ before after LiveTrue FlushFalse Capture Fault.
 rewrite Reset NoWBFlush in NextFlush. rewrite NextFlush in FirstClear. discriminate FirstClear.
Qed.
Theorem same_issue_selected_ex_no_fault choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue right:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue=[::true] ->
 ~DUTLSUFaultRedirect.DUTLSUFaultRedirect.fault issue.
Proof.
 move=>Slot At Selected.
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
 destruct Result as[Recorded Result].
 destruct Result as[Past Result].
 destruct Result as[Same Result].
 destruct Result as[Events Result].
 rename Result into Rest.
 rewrite At in Recorded. injection Recorded as Equal. subst issue_store. subst issue.
 exact(window_selected_ex_no_fault choices k states tokens stores events Ledger owner (ActualRegisterLane.ActualRegisterLane.lane_store view) past_tokens newer earlier second first right ltac:(right;right;exact Slot)Events Selected).
Qed.
Print Assumptions same_issue_selected_ex_no_fault.
End RFIssueSurvivingFaultExclusion.
