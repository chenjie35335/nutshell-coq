From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import RFIssueSelectedForwardLedger RFIssuePendingALUForwardEffect EXIssueOperandSelection.
Module RFIssuePendingOperandValues.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition pending_value ex wb right issue first := low 64
 (if ex then Store.acc 8025%num(event_store first)
 else if wb then Store.acc 8025%num issue
 else DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value right issue).
Definition operand_values issue first := exists ex1 wb1 ex2 wb2,
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue false ex1 wb1 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue true ex2 wb2 /\
 (Store.acc 8103%num issue=[::false] ->Store.acc 8326%num issue=pending_value ex1 wb1 false issue first) /\
 (Store.acc 8102%num issue=[::false] ->Store.acc 8325%num issue=pending_value ex2 wb2 true issue first).
Lemma recorded_operand_values choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue first:
 stores owner=Some issue ->
 (forall right,Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue=[::true] ->Store.acc 8025%num(event_store first)=Store.acc 8017%num issue) ->
 operand_values issue first.
Proof.
 move=>At ExData.
 have [ex1[wb1[ex2[wb2[Flags[Writer1[Writer2[Left Right]]]]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores History owner issue At.
 have [E1[W1[E2 W2]]]:=Flags.
 exists ex1,wb1,ex2,wb2. split;first exact Flags. split;first exact Writer1. split;first exact Writer2. split.
 - intro Kind. rewrite(Left Kind). destruct ex1;last reflexivity.
   unfold DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded,pending_value. rewrite(ExData false E1). reflexivity.
 - intro Kind. rewrite(Right Kind). destruct ex2;last reflexivity.
   unfold DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded,pending_value. rewrite(ExData true E2). reflexivity.
Qed.
Theorem same_issue_pending_operand_values choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists state issue_store older inputs past_states past_tokens past_stores earlier second first
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs past_states),
 LoCircuit.LoCircuit.state_at[::]states=Some state /\
 stores owner=Some issue_store /\
 ledger_history choices owner past_states past_tokens past_stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 event_cycle first=owner.+1 /\event_cycle second=owner.+2 /\
 event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token past_tokens /\
 event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token past_tokens /\
 (forall id,Nat.lt id owner ->stores id=past_stores id) /\
 physical_event choices first /\physical_event choices second /\
 recorded_event k stores first /\recorded_event k stores second /\
 (forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 let index:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)in
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.current_values state)=
 apply_event index second(apply_event index first(Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) /\
 operand_values issue_store first /\
 (forall right,Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)issue_store=[::true] ->
 Store.acc 8029%num issue_store=[::true] /\ Store.acc 8027%num issue_store=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)issue_store) /\
 (forall right,Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue_store=[::true] ->Store.acc 7967%num issue_store=from_nat 3 0 ->
 Store.acc 8025%num(event_store first)=Store.acc 8017%num issue_store /\
 Store.acc 8027%num(event_store first)=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)issue_store /\
 Store.acc 8029%num(event_store first)=[::true]).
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
 exists state,issue_store,older,inputs,past_states,past_tokens,past_stores,earlier,second,first,view.
 split;first exact Root. split;first exact At. split;first exact Past. split;first exact Same. split;first exact C1. split;first exact C2. split;first exact S1. split;first exact S2. split;first exact Preserve. split;first exact P1. split;first exact P2. split;first exact R1. split;first exact R2. split.
 - intros d Member index. rewrite(Replay d Member).
   have Collapse:=RFIssueReplayCollapse.RFIssueReplayCollapse.actual_empty_prefix_replay choices k states tokens stores events newer _ index Ledger Events Empty.
   rewrite Collapse.
   have Next:=ReferenceRFLedgerValues.ReferenceRFLedgerValues.ledger_next_values choices owner past_states past_tokens past_stores earlier Past older inputs view d Member.
   rewrite -Same in Next. rewrite Next. reflexivity.
 - have Present:EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens by right;right;exact Slot.
   have ExData:forall right,Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue_store=[::true] ->Store.acc 8025%num(event_store first)=Store.acc 8017%num issue_store.
   { intros right Selected. exact(RFIssueSelectedForwardLedger.RFIssueSelectedForwardLedger.window_ex_forward choices k states tokens stores events Ledger owner issue_store past_tokens newer earlier second first right Present Events Selected). }
   split;first exact(recorded_operand_values choices k states tokens stores History owner issue_store first At ExData). split.
   + intros right Selected. rewrite Same in Selected. have [Write Destination]:=DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.wb_selected_ports view right Selected.
     rewrite Same. split;first exact Write. symmetry;exact Destination.
   + intros right Selected ALU. exact(RFIssuePendingALUForwardEffect.RFIssuePendingALUForwardEffect.window_alu_forward choices k states tokens stores events Ledger owner issue_store past_tokens newer earlier second first right Present Events Selected ALU).
Qed.
Print Assumptions same_issue_pending_operand_values.
End RFIssuePendingOperandValues.
