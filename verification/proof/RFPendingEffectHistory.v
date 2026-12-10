From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFPendingEffect EXWBCheckerInstructionHistory.
Module RFPendingEffectHistory.
Local Opaque lo_module_0 lo_module_0_ports lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
(* RF physical effects and instruction identities follow the same actual
 evaluated views. No architectural RF correspondence is assumed. *)
Inductive history (choices:LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> LoCircuit.LoCircuit.circuit_state -> NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens -> (nat -> bits) -> seq NutProof.RFPendingEffect.RFPendingEffect.effect -> Prop :=
| first : forall initial_inputs initial k inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::] initial inputs false = Some states ->
 history choices k states NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens (fun _ => [::]) [::]
| advance : forall k older i0 s0 i1 s1 t origin events
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
 history choices k s0 t origin events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 history choices k.+1 s1 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) t)
 (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) origin)
 (NutProof.RFPendingEffect.RFPendingEffect.actual_effect v0 k t :: events).
Lemma projects_tokens choices k states t origin events :
 history choices k states t origin events -> NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states t.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - exact (NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact (NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_next choices k older i0 s0 i1 s1 t v0 v1 IH Evaluate).
Qed.
Lemma projects_origins choices k states t origin events :
 history choices k states t origin events -> NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_history choices k states t origin.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - exact (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_next choices k older i0 s0 i1 s1 t origin v0 v1 IH Evaluate).
Qed.
Lemma token_history_has_joint choices k states t : NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states t ->
 exists origin events, history choices k states t origin events.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t v0 v1 History IH Evaluate].
 - exists (fun _=>[::]),[::]. exact (first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as [origin [events Joint]].
   exists (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) origin),
    (NutProof.RFPendingEffect.RFPendingEffect.actual_effect v0 k t::events).
   exact (advance choices k older i0 s0 i1 s1 t origin events v0 v1 Joint Evaluate).
Qed.
Lemma physical choices k states t origin events : history choices k states t origin events ->
 List.Forall NutProof.RFPendingEffect.RFPendingEffect.physical_contract events.
Proof.
 intro History. induction History.
 - constructor.
 - constructor; [exact (NutProof.RFPendingEffect.RFPendingEffect.actual_effect_contract v0 k t)|exact IHHistory].
Qed.
Lemma payload choices k states t origin events : history choices k states t origin events ->
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\ NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.instruction_correspondence (LoCircuit.LoCircuit.current_values state) t origin.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   unfold NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.instruction_correspondence, NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens. cbn. repeat split; intros; discriminate.
 - destruct IH as [state [Root Payload]].
   have Same : state = NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { have Root0 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Root0. exact (Some_inj Root0). }
   subst state.
   have TokenHistory := projects_tokens choices k s0 t origin events History.
   destruct (NutProof.EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 t TokenHistory) as [last Order].
   exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   exact (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.advance_instruction_correspondence choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 k last t origin Order Payload).
Qed.
Definition recorded_origins k (origin:nat -> bits) (events:seq NutProof.RFPendingEffect.RFPendingEffect.effect) : Prop :=
 forall e, List.In e events -> forall id, NutProof.RFPendingEffect.RFPendingEffect.effect_wb_token e = Some id ->
 Nat.lt id k /\ NutProof.RFPendingEffect.RFPendingEffect.effect_wb_instruction e = LoCircuit.LoCircuit.fit (Fuint 64) (origin id).
Lemma events_keep_origins choices k states t origin events : history choices k states t origin events ->
 recorded_origins k origin events.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros e Member. destruct Member.
 - intros e Member id Slot. destruct Member as [Equal|Member].
   + subst e. change (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t = Some id) in Slot.
     have TokenHistory := projects_tokens choices k s0 t origin events History.
     destruct (NutProof.EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 t TokenHistory) as [last Order].
     destruct Order as [_ [_ [WBBound _]]].
     have Bound : Nat.lt id k.
     { unfold NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in WBBound. by rewrite Slot in WBBound. }
     destruct (payload choices k s0 t origin events History) as [state [Root Payload]].
     rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) in Root. have Same := Some_inj Root.
     rewrite -Same in Payload. destruct Payload as [_ [WB _]].
     split; first lia.
     change (Store.acc (7920%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) = LoCircuit.LoCircuit.fit (Fuint 64) (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) origin id)).
     rewrite (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue_old k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) origin (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t) id WBBound Slot).
     exact (WB id Slot).
   + have [Bound Recorded] := IH e Member id Slot.
     split; first lia.
     rewrite (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue_old k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) origin (Some id) id Bound Logic.eq_refl).
     exact Recorded.
Qed.
Lemma history_slots choices k states t origin events : history choices k states t origin events ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (LoCircuit.LoCircuit.current_values state) t.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split.
   + exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   + exact (NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.first_slot_validity choices initial_inputs initial k inputs states view Initialize).
 - destruct IH as [state [Root Slots]].
   have Same : state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { have Root0:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Root0. exact (Some_inj Root0). }
   subst state.
   exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split.
   + exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   + exact (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices
      (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 k t Slots).
Qed.
Lemma writes_owned choices k states t origin events : history choices k states t origin events ->
 List.Forall (fun e => NutProof.RFPendingEffect.RFPendingEffect.writes e=true ->
 exists id, NutProof.RFPendingEffect.RFPendingEffect.effect_wb_token e=Some id) events.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - constructor.
 - constructor; last exact IH.
   destruct (history_slots choices k s0 t origin events History) as [state [Root Slots]].
   have Same : state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { have Root0:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Root0. exact (Some_inj Root0). }
   subst state. move=> Write.
   exact (NutProof.RFPendingEffect.RFPendingEffect.actual_write_has_owner v0 k t Slots Write).
Qed.
Print Assumptions writes_owned.
Theorem execute_nonempty_samples_effects choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial = Some final ->
 exists cycle t state origin events,
 history choices cycle final t origin events /\ LoCircuit.LoCircuit.state_at [::] final = Some state /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (LoCircuit.LoCircuit.current_values state) t /\ NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_history choices cycle final t origin /\
 NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.instruction_correspondence (LoCircuit.LoCircuit.current_values state) t origin /\ List.Forall NutProof.RFPendingEffect.RFPendingEffect.physical_contract events /\ recorded_origins cycle origin events.
Proof.
 intros Initialize Run.
 destruct (NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.execute_nonempty_samples_tokens choices initial_inputs initial k sample samples final Initialize Run)
 as [cycle [t [state [Tokens [Root Valid]]]]].
 destruct (token_history_has_joint choices cycle final t Tokens) as [origin [events Joint]].
 destruct (payload choices cycle final t origin events Joint) as [payload_state [PayloadRoot Payload]].
 have Same : payload_state = state.
 { rewrite Root in PayloadRoot. symmetry. exact (Some_inj PayloadRoot). }
 subst payload_state.
 exists cycle,t,state,origin,events.
 exact (conj Joint (conj Root (conj Valid
 (conj (projects_origins choices cycle final t origin events Joint)
 (conj Payload (conj (physical choices cycle final t origin events Joint)
 (events_keep_origins choices cycle final t origin events Joint))))))).
Qed.
Print Assumptions execute_nonempty_samples_effects.
Print Assumptions payload.
Print Assumptions events_keep_origins.
End RFPendingEffectHistory.
