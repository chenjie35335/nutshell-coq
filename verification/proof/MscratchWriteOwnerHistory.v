From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchWriteOwner MscratchInstructionBindings MscratchJointEffectHistory EXWBCheckerInstructionHistory EXWBCheckerTokenStep ParameterizedRFTransitionCone.
Module MscratchWriteOwnerHistory.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma instruction_from_ex {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41537%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (7678%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 have First := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41537%num) (8008%num) 64
 ltac:(apply MscratchInstructionBindings.MscratchInstructionBindings.member_pending; cbn [MscratchInstructionBindings.MscratchInstructionBindings.statements List.In]; tauto)
 ltac:(apply MscratchInstructionBindings.MscratchInstructionBindings.wire_type; cbn [MscratchInstructionBindings.MscratchInstructionBindings.wires List.In]; tauto).
 have Second := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8008%num) (7678%num) 64
 ltac:(apply MscratchInstructionBindings.MscratchInstructionBindings.member_pending; cbn [MscratchInstructionBindings.MscratchInstructionBindings.statements List.In]; tauto)
 ltac:(apply MscratchInstructionBindings.MscratchInstructionBindings.wire_type; cbn [MscratchInstructionBindings.MscratchInstructionBindings.wires List.In]; tauto).
 by rewrite First Second ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma write_payload_owned {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tokens origin :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) tokens ->
 EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.instruction_correspondence (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) tokens origin ->
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 exists id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\
 Store.acc (41537%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (origin id).
Proof.
 move=> Validity [EX Other] Active.
 have [id Owner] := MscratchWriteOwner.MscratchWriteOwner.actual_write_has_ex_owner view tokens Validity Active.
 exists id. split; first exact Owner.
 by rewrite instruction_from_ex (EX id Owner) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma history_validity choices cycle states tokens origin events :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices cycle states tokens origin events ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values state) tokens.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   exact (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.first_slot_validity choices initial_inputs initial k inputs states view Initialize).
 - destruct IH as [state [Root Validity]].
   rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) in Root. have Same:=Some_inj Root. subst state.
   exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   exact (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 k tokens Validity).
Qed.
Definition owned_effect (e:MscratchPendingEffect.MscratchPendingEffect.effect) : Prop :=
 MscratchPendingEffect.MscratchPendingEffect.effect_write e=true ->
 exists id, MscratchPendingEffect.MscratchPendingEffect.effect_ex_token e=Some id /\
 MscratchPendingEffect.MscratchPendingEffect.effect_csr_instruction e=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (MscratchPendingEffect.MscratchPendingEffect.effect_ex_instruction e).
Lemma history_effects_owned choices cycle states tokens origin events :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices cycle states tokens origin events ->
 List.Forall owned_effect events.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - constructor.
 - constructor; last exact IH.
   unfold owned_effect, MscratchPendingEffect.MscratchPendingEffect.actual_effect.
   cbn [MscratchPendingEffect.MscratchPendingEffect.effect_write MscratchPendingEffect.MscratchPendingEffect.effect_ex_token MscratchPendingEffect.MscratchPendingEffect.effect_csr_instruction MscratchPendingEffect.MscratchPendingEffect.effect_ex_instruction].
   move=> Active.
   change (~~is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))=true) in Active.
   have Nonzero : is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))=false.
   { destruct (is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))) eqn:Z; [discriminate Active|reflexivity]. }
   have [state [Root Validity]]:=history_validity choices k s0 tokens origin events History.
   rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) in Root. have Same:=Some_inj Root. subst state.
   have [id Owner]:=MscratchWriteOwner.MscratchWriteOwner.actual_write_has_ex_owner v0 tokens Validity Nonzero.
   exists id. split; [exact Owner|exact (instruction_from_ex v0)].
Qed.
Theorem history_writes_have_recorded_origins choices cycle states tokens origin events :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices cycle states tokens origin events ->
 forall e, List.In e events -> MscratchPendingEffect.MscratchPendingEffect.effect_write e=true ->
 exists id, MscratchPendingEffect.MscratchPendingEffect.effect_ex_token e=Some id /\
 MscratchPendingEffect.MscratchPendingEffect.effect_csr_instruction e=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (origin id).
Proof.
 move=> History e Member Active.
 have Owned:=(proj1 (List.Forall_forall _ _) (history_effects_owned choices cycle states tokens origin events History)) e Member.
 have [id [Owner Payload]]:=Owned Active.
 have [_ Origin]:=MscratchJointEffectHistory.MscratchJointEffectHistory.events_keep_origins choices cycle states tokens origin events History e Member id Owner.
 exists id. split; first exact Owner.
 by rewrite Payload Origin ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem execute_nonempty_samples_write_owned choices initial_inputs initial k sample samples final phase previous current_inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous current_inputs final) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 exists cycle tokens origin id events,
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices cycle final tokens origin events /\
 EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_history choices cycle final tokens origin /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\
 Store.acc (41537%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (origin id).
Proof.
 move=> Initialize Execute Active.
 destruct (MscratchJointEffectHistory.MscratchJointEffectHistory.execute_nonempty_samples_effects choices initial_inputs initial k sample samples final Initialize Execute)
 as [cycle [tokens [state [origin [events Facts]]]]].
 destruct Facts as [Joint [Root [Validity [Origins [Instructions [Contracts Recorded]]]]]].
 rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. have Same:=Some_inj Root. subst state.
 have [id [Owner Word]]:=write_payload_owned view tokens origin Validity Instructions Active.
 exists cycle,tokens,origin,id,events. repeat split; assumption.
Qed.
Print Assumptions instruction_from_ex.
Print Assumptions history_writes_have_recorded_origins.
Print Assumptions execute_nonempty_samples_write_owned.
End MscratchWriteOwnerHistory.
