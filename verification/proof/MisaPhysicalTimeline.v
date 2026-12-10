From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MisaPendingEffect MisaJointEffectHistory MisaActualWrite MisaWriteOwner MscratchPhaseControl MscratchPendingEffect MscratchPhysicalTimeline EXWBCheckerTokenStep EXWBCheckerTokenHistory EXWBCheckerInstructionHistory ParameterizedRFTransitionCone.
Module MisaPhysicalTimeline.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module X:=MisaPendingEffect.MisaPendingEffect.
Module H:=MisaJointEffectHistory.MisaJointEffectHistory.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module S:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module I:=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.
Module T:=MscratchPhysicalTimeline.MscratchPhysicalTimeline.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition latest (store:Store.t) (events:seq E.effect) : Prop :=
 match events with
 | newest::_=>Store.acc (41911%num) store=E.effect_new newest /\
 Store.acc (41912%num) store=E.effect_delayed newest
 | _=>True
 end.
Theorem history_timeline choices cycle states tokens origin events :
 H.history choices cycle states tokens origin events ->
 exists state, C.state_at [::] states=Some state /\ latest (C.current_values state) events /\ T.linked events.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exists (V.view_state view). split; first exact (V.view_root view). by split.
 - destruct IH as [state [Root [Latest Linked]]].
   rewrite (V.view_root v0) in Root. have Same:=Some_inj Root. subst state.
   have [Current Delayed]:=X.commits_to_next_view choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
   older i0 s0 i1 s1 v0 v1 k (S.ex_token tokens) (S.wb_token tokens) (S.checker_token tokens).
   exists (V.view_state v1). split; first exact (V.view_root v1). split.
   + split; assumption.
   + destruct events as [|previous rest]; first exact Logic.I.
     split; last exact Linked. exact (proj1 Latest).
Qed.
Lemma history_slot_validity choices cycle states tokens origin events :
 H.history choices cycle states tokens origin events ->
 exists state, C.state_at [::] states=Some state /\ S.slot_validity (C.current_values state) tokens.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exists (V.view_state view). split; first exact (V.view_root view).
   exact (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.first_slot_validity choices initial_inputs initial k inputs states view Initialize).
 - destruct IH as [state [Root Validity]].
   rewrite (V.view_root v0) in Root. have Same:=Some_inj Root. subst state.
   exists (V.view_state v1). split; first exact (V.view_root v1).
   exact (S.advance_preserves_slot_validity choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 k tokens Validity).
Qed.
Definition data_contract (effect:E.effect) : Prop :=
 E.effect_reset effect=false -> E.effect_new effect=
 if E.effect_write effect then C.fit (Fuint 64) (E.effect_wdata effect)
 else C.fit (Fuint 64) (E.effect_old effect).
Lemma actual_data_contract {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) cycle ex wb checker :
 data_contract (X.actual_effect view cycle ex wb checker).
Proof.
 unfold data_contract,X.actual_effect. cbn [E.effect_reset E.effect_new E.effect_write E.effect_wdata E.effect_old].
 move=> NoReset.
 have Reset:is_zero (Store.acc (41544%num) (C.current_values (V.view_state view)))=true.
 { case Zero:(is_zero (Store.acc (41544%num) (C.current_values (V.view_state view))));first reflexivity. by rewrite Zero in NoReset. }
 rewrite (MisaActualWrite.MisaActualWrite.actual_update view Reset).
 by case:(is_zero (Store.acc (43903%num) (C.current_values (V.view_state view)))).
Qed.
Theorem history_data_contract choices cycle states tokens origin events :
 H.history choices cycle states tokens origin events -> List.Forall data_contract events.
Proof. move=> History. induction History;constructor;try exact IHHistory. exact (actual_data_contract v0 k (S.ex_token t) (S.wb_token t) (S.checker_token t)). Qed.
Definition owned_effect (effect:E.effect) : Prop :=
 E.effect_write effect=true -> exists id,E.effect_ex_token effect=Some id.
Lemma history_effects_owned choices cycle states tokens origin events :
 H.history choices cycle states tokens origin events -> List.Forall owned_effect events.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - constructor.
 - constructor; last exact IH. unfold owned_effect,X.actual_effect. cbn [E.effect_write E.effect_ex_token].
   move=> Active.
   have Nonzero:is_zero (Store.acc (43903%num) (C.current_values (V.view_state v0)))=false.
   { case Zero:(is_zero (Store.acc (43903%num) (C.current_values (V.view_state v0))));last reflexivity. by rewrite Zero in Active. }
   have [state [Root Validity]]:=history_slot_validity choices k s0 tokens origin events History.
   rewrite (V.view_root v0) in Root. have Same:=Some_inj Root. subst state.
   exact (MisaWriteOwner.MisaWriteOwner.actual_write_has_ex_owner v0 tokens Validity Nonzero).
Qed.
Theorem history_writes_have_origins choices cycle states tokens origin events :
 H.history choices cycle states tokens origin events -> forall effect,
 List.In effect events -> E.effect_write effect=true ->
 exists id,E.effect_ex_token effect=Some id /\ E.effect_ex_instruction effect=C.fit (Fuint 64) (origin id).
Proof.
 move=> History effect Member Active.
 have Owned:=(proj1 (List.Forall_forall _ _) (history_effects_owned choices cycle states tokens origin events History)) effect Member.
 have [id Owner]:=Owned Active.
 have [_ Word]:=H.events_keep_origins choices cycle states tokens origin events History effect Member id Owner.
 exists id. split;assumption.
Qed.
Lemma wb_event_head choices cycle states tokens origin events id :
 H.history choices cycle states tokens origin events -> S.wb_token tokens=Some id ->
 exists target tail, events=target::tail /\ E.effect_ex_token target=Some id /\ E.effect_reset target=false.
Proof.
 move=> History. destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History Evaluate].
 - move=> Slot. discriminate Slot.
 - move=> Slot. cbn [S.advance_tokens S.wb_token] in Slot.
   case Gate:(is_zero (Store.acc (1297%num) (C.current_values (V.view_state v0))) &&
    is_zero (Store.acc (8320%num) (C.current_values (V.view_state v0))) &&
    ~~is_zero (Store.acc (8256%num) (C.current_values (V.view_state v0)))) in Slot;last discriminate Slot.
   have Reset:is_zero (Store.acc (1297%num) (C.current_values (V.view_state v0)))=true.
   { move/andP:Gate=>[Both _]. by move/andP:Both=>[Reset _]. }
   eexists. exists events. split;first reflexivity. split;first exact Slot.
   change (~~is_zero (Store.acc (41544%num) (C.current_values (V.view_state v0)))=false).
   by rewrite MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal Reset.
Qed.
Lemma checker_effect_second choices cycle states tokens origin events id :
 H.history choices cycle states tokens origin events -> S.checker_token tokens=Some id ->
 exists newest target tail, events=newest::target::tail /\ E.effect_ex_token target=Some id /\ E.effect_reset target=false.
Proof.
 move=> History. destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History Evaluate].
 - move=> Slot. discriminate Slot.
 - move=> Slot. cbn [S.advance_tokens S.checker_token] in Slot.
   case Reset:(is_zero (Store.acc (7922%num) (C.current_values (V.view_state v0)))) in Slot;last discriminate Slot.
   have [target [tail [Events [Owner NoReset]]]]:=wb_event_head choices k s0 tokens origin events id History Slot.
   eexists. exists target,tail. split;first by rewrite Events. split;assumption.
Qed.
Theorem checker_effect_state choices cycle states tokens origin events previous inputs
 (view:V.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) previous inputs states) id :
 H.history choices cycle states tokens origin events -> S.checker_token tokens=Some id ->
 exists newest target tail,
 events=newest::target::tail /\ E.effect_ex_token target=Some id /\ E.effect_reset target=false /\
 E.effect_new target=(if E.effect_write target then C.fit (Fuint 64) (E.effect_wdata target) else C.fit (Fuint 64) (E.effect_old target)) /\
 Store.acc (41912%num) (C.current_values (V.view_state view))=C.fit (Fuint 64) (E.effect_new target) /\
 Store.acc (9773%num) (C.current_values (V.view_state view))=I.checker_word (E.effect_ex_instruction target) /\
 is_zero (Store.acc (9772%num) (C.current_values (V.view_state view)))=false.
Proof.
 move=> History Checker.
 have [newest [target [tail [Events [Owner NoReset]]]]]:=checker_effect_second choices cycle states tokens origin events id History Checker.
 have [state [Root [Latest Links]]]:=history_timeline choices cycle states tokens origin events History.
 rewrite (V.view_root view) in Root. have Same:=Some_inj Root. subst state.
 have Contracts:=H.delayed choices cycle states tokens origin events History.
 rewrite Events in Latest,Links,Contracts.
 have Delayed:=List.Forall_inv Contracts. unfold X.delayed_contract in Delayed.
 have Delay:Store.acc (41912%num) (C.current_values (V.view_state view))=C.fit (Fuint 64) (E.effect_new target).
 { by rewrite (proj2 Latest) Delayed (proj1 Links). }
 have Member:List.In target events by rewrite Events;right;left.
 have DataFacts:=history_data_contract choices cycle states tokens origin events History.
 have Data:=(proj1 (List.Forall_forall _ _) DataFacts) target Member NoReset.
 have [_ Origin]:=H.events_keep_origins choices cycle states tokens origin events History target Member id Owner.
 have [state [PayloadRoot [_ [_ Payload]]]]:=H.payload choices cycle states tokens origin events History.
 rewrite (V.view_root view) in PayloadRoot. have PayloadSame:=Some_inj PayloadRoot. subst state.
 have Raw:=Payload id Checker.
 have Stable:I.checker_word (E.effect_ex_instruction target)=I.checker_word (origin id).
 { by rewrite /I.checker_word Origin !P.fit_idempotent. }
 rewrite -Stable in Raw.
 have [state [ValidRoot [_ [_ Validity]]]]:=history_slot_validity choices cycle states tokens origin events History.
 rewrite (V.view_root view) in ValidRoot. have ValidSame:=Some_inj ValidRoot. subst state.
 rewrite Checker in Validity. cbn [S.occupied] in Validity. unfold S.active in Validity.
 have Valid:is_zero (Store.acc (9772%num) (C.current_values (V.view_state view)))=false.
 { case Zero:(is_zero (Store.acc (9772%num) (C.current_values (V.view_state view))));last reflexivity. by rewrite Zero in Validity. }
 exists newest,target,tail. split;first exact Events. split;first exact Owner.
 split;first exact NoReset. split;first exact Data. split;first exact Delay. split;assumption.
Qed.
Print Assumptions history_timeline.
Print Assumptions history_data_contract.
Print Assumptions history_writes_have_origins.
Print Assumptions checker_effect_state.
End MisaPhysicalTimeline.
