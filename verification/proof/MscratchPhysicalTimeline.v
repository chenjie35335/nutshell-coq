From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView MscratchJointEffectHistory MscratchPendingEffect ActualRegisterLane MscratchRegisterBindings MscratchHistoryFrames ParameterizedRFTransitionCone.
Module MscratchPhysicalTimeline.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=MscratchJointEffectHistory.MscratchJointEffectHistory.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Fixpoint linked (events:seq E.effect) : Prop :=
 match events with
 | newest::((older::_) as rest)=>E.effect_old newest=E.effect_new older /\ linked rest
 | _=>True
 end.
Definition latest (store:Store.t) (events:seq E.effect) : Prop :=
 match events with
 | newest::_=>Store.acc (41899%num) store=E.effect_new newest /\
 Store.acc (41900%num) store=E.effect_delayed newest
 | _=>True
 end.
Definition held (effect:E.effect) : Prop :=E.effect_reset effect=false /\ E.effect_write effect=false.
Theorem history_timeline choices cycle states tokens origin events :
 H.history choices cycle states tokens origin events ->
 exists state, C.state_at [::] states=Some state /\ latest (C.current_values state) events /\ linked events.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exists (V.view_state view). split; first exact (V.view_root view). by split.
 - destruct IH as [state [Root [Latest Linked]]].
   rewrite (V.view_root v0) in Root. have Same:=Some_inj Root. subst state.
   have Current:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41899%num) 64 (41545%num)
   MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix
   (V.view_state v0) (V.view_root v0) MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split
   MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after MscratchHistoryFrames.MscratchHistoryFrames.dut_pending_frame.
   have Delayed:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41900%num) 64 (41545%num)
   MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_suffix
   (V.view_state v0) (V.view_root v0) MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_split
   MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_after MscratchHistoryFrames.MscratchHistoryFrames.delay_pending_frame.
   exists (V.view_state v1). split; first exact (V.view_root v1). split.
   + split; assumption.
   + destruct events as [|previous rest]; first exact I.
     split; last exact Linked. exact (proj1 Latest).
Qed.
Lemma held_interval prefix target tail newest :
 linked (newest::(prefix++target::tail)) ->
 List.Forall E.physical_contract (prefix++target::tail) ->
 List.Forall held prefix ->
 C.fit (Fuint 64) (E.effect_old newest)=C.fit (Fuint 64) (E.effect_new target).
Proof.
 revert newest. induction prefix as [|next rest IH]; move=> newest Links Physical Holds.
 - destruct Links as [Link _]. by rewrite Link.
 - destruct Links as [Link TailLinks].
   have NextPhysical:=List.Forall_inv Physical.
   have TailPhysical:=List.Forall_inv_tail Physical.
   have [Reset Write]:=List.Forall_inv Holds.
   have TailHolds:=List.Forall_inv_tail Holds.
   destruct NextPhysical as [NextValue _]. rewrite Reset Write in NextValue.
   rewrite Link NextValue P.fit_idempotent.
   exact (IH next TailLinks TailPhysical TailHolds).
Qed.
Theorem history_delayed_after_held choices cycle states tokens origin events previous inputs
 (view:V.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) previous inputs states)
 newest prefix target tail :
 H.history choices cycle states tokens origin events ->
 events=newest::(prefix++target::tail) ->
 List.Forall held prefix ->
 Store.acc (41900%num) (C.current_values (V.view_state view))=C.fit (Fuint 64) (E.effect_new target).
Proof.
 move=> History Events Holds.
 have [state [Root [Latest Links]]]:=history_timeline choices cycle states tokens origin events History.
 rewrite (V.view_root view) in Root. have Same:=Some_inj Root. subst state.
 have Physical:=H.physical choices cycle states tokens origin events History.
 rewrite Events in Latest,Links,Physical.
 have [_ Delayed]:=List.Forall_inv Physical.
 rewrite (proj2 Latest) Delayed.
 exact (held_interval prefix target tail newest Links (List.Forall_inv_tail Physical) Holds).
Qed.
Print Assumptions history_timeline.
Print Assumptions history_delayed_after_held.
End MscratchPhysicalTimeline.
