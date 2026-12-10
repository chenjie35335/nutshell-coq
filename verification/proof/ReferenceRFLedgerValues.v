From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import RFIssueReplayCollapse.
Module ReferenceRFLedgerValues.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem ledger_values choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) :
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.current_values state)=
 replay(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))events.
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 tokens stores events v0 v1 History IH Evaluate].
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   intros d InLayouts.
   have Member:=lane_member d InLayouts. set p:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d.
   have [initial_state[InitialRoot[_ Zero]]]:=ReferenceRFSharedInitialization.ReferenceRFSharedInitialization.initial_lane_zero p choices initial_inputs initial Member Initialize.
   have [_ After]:=ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_declaration_frames p Member.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)64(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)
   (take(ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p)NutCoreModel.lo_module_0_stmts)
   (drop(ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p).+1 NutCoreModel.lo_module_0_stmts)initial_state InitialRoot
   (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_declaration_split p Member)After(ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_pending_frame p Member).
   rewrite Carry Zero. reflexivity.
 - destruct IH as[state[Root Replay]].
   have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Other. exact(Some_inj Other). }
   subst state.
   have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events History.
   have [Updates Owner]:=checker_owned_effect choices k s0 tokens stores Origin older i0 v0.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   intros d InLayouts. have Member:=lane_member d InLayouts.
   rewrite(ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Member).
   rewrite(Updates d InLayouts).
   change(owned_transition(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store v0)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)
   (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store v0))=
   owned_transition(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store v0)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)
   (replay(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))events)).
   rewrite(Replay d InLayouts). reflexivity.
Qed.
Theorem ledger_view_values choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states) :
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 replay(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))events.
Proof.
 have [state[Root Values]]:=ledger_values choices k states tokens stores events History.
 have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact(Some_inj Other). }
 subst state. exact Values.
Qed.
Theorem ledger_next_values choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states) :
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 apply_event(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))
 (LedgerEvent k(ActualRegisterLane.ActualRegisterLane.lane_store view)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens))
 (replay(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))events).
Proof.
 intros d Member.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k states tokens stores events History.
 have [Updates Owner]:=checker_owned_effect choices k states tokens stores Origin older inputs view.
 rewrite(Updates d Member). unfold apply_event;cbn[event_store event_owner].
 rewrite(ledger_view_values choices k states tokens stores events History older inputs view d Member). reflexivity.
Qed.
Print Assumptions ledger_next_values.

End ReferenceRFLedgerValues.
