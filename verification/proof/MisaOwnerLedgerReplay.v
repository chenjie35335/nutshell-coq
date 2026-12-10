From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaPhysicalTimeline MisaJointEffectHistory MisaPendingEffect MisaResetOverwriteAnchors MisaReferenceInitialValue MscratchPendingEffect MscratchPhysicalTimeline.
Module MisaOwnerLedgerReplay.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module X:=MisaPendingEffect.MisaPendingEffect.
Module H:=MisaJointEffectHistory.MisaJointEffectHistory.
Module T:=MisaPhysicalTimeline.MisaPhysicalTimeline.
Module L:=MscratchPhysicalTimeline.MscratchPhysicalTimeline.
Module S:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module I:=MisaReferenceInitialValue.MisaReferenceInitialValue.
(* None means that the recorded suffix contains neither reset nor write.
   Some(None,value) is a reset seed, Some(Some id,value) an owned write seed.
   A hold carries both the source owner and value through actual clock edges. *)
Fixpoint replay (events:seq E.effect) : option(option nat*bits) :=
 match events with
 | [::]=>None
 | e::older=>
   if E.effect_reset e then Some(None,I.initial)
   else if E.effect_write e then Some(E.effect_ex_token e,C.fit(Fuint 64)(E.effect_wdata e))
   else match replay older with
        |Some(owner,value)=>Some(owner,C.fit(Fuint 64)value)
        |None=>None end
 end.
Definition reset_contract(e:E.effect):Prop:=E.effect_reset e=true ->E.effect_new e=I.initial.
Lemma actual_reset_contract {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) cycle ex wb checker:
 reset_contract(X.actual_effect view cycle ex wb checker).
Proof.
 unfold reset_contract,X.actual_effect. cbn[E.effect_reset E.effect_new]. move=>Reset.
 have Active:is_zero(Store.acc 41544%num(C.current_values(V.view_state view)))=false.
 { case Zero:(is_zero(Store.acc 41544%num(C.current_values(V.view_state view))));last reflexivity.
   by rewrite Zero in Reset. }
 exact(proj1(MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.reset_next_common view Active)).
Qed.
Lemma history_reset_contract choices cycle states tokens origin events:
 H.history choices cycle states tokens origin events ->List.Forall reset_contract events.
Proof.
 move=>History. induction History;constructor;try exact IHHistory.
 exact(actual_reset_contract v0 k(S.ex_token t)(S.wb_token t)(S.checker_token t)).
Qed.
(* No register-equality hypothesis: links are the independently proved
   actual next/current clock carry of the SAME evaluated history. *)
Lemma replay_sound events:
 L.linked events ->List.Forall T.data_contract events ->List.Forall reset_contract events ->
 forall newest tail owner value,events=newest::tail ->replay events=Some(owner,value) ->
 E.effect_new newest=value.
Proof.
 induction events as[|e rest IH];first by move=>_ _ _ newest tail owner value Impossible;discriminate Impossible.
 move=>Links Data Resets newest tail owner value Shape. inversion Shape;subst newest tail.
 have DataHead:=List.Forall_inv Data. have ResetHead:=List.Forall_inv Resets.
 cbn[replay]. case Reset:(E.effect_reset e).
 - move=>[= Owner Value]. rewrite -Value. exact(ResetHead Reset).
 - case Write:(E.effect_write e).
   + move=>[= Owner Value]. rewrite -Value. by rewrite(DataHead Reset)Write.
   + case Saved:(replay rest)=>[[seed word]|];last discriminate.
     move=>[= Owner Value]. rewrite -Value.
     destruct rest as[|previous older];first discriminate Saved.
     have[Carry TailLinks]:=Links.
     have Previous:E.effect_new previous=word.
     { exact(IH TailLinks(List.Forall_inv_tail Data)(List.Forall_inv_tail Resets) previous older seed word Logic.eq_refl Saved). }
     by rewrite(DataHead Reset)Write Carry Previous.
Qed.
Theorem actual_current_replayed choices cycle states tokens origin events previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states) owner value:
 H.history choices cycle states tokens origin events ->replay events=Some(owner,value) ->
 Store.acc 41911%num(C.current_values(V.view_state view))=value.
Proof.
 move=>History Saved.
 have[state[Root[Latest Links]]]:=T.history_timeline choices cycle states tokens origin events History.
 rewrite(V.view_root view)in Root. have Same:=Some_inj Root. subst state.
 destruct events as[|e tail];first discriminate Saved.
 rewrite(proj1 Latest).
 exact(replay_sound(e::tail)Links(T.history_data_contract choices cycle states tokens origin(e::tail)History)
 (history_reset_contract choices cycle states tokens origin(e::tail)History)e tail owner value Logic.eq_refl Saved).
Qed.
(* The newest event may be a younger EX owner. The checker observes the
   target suffix, one event behind, via41912, not current41911. *)
Theorem actual_checker_replayed choices cycle states tokens origin events previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states) id:
 H.history choices cycle states tokens origin events ->S.checker_token tokens=Some id ->
 exists newest target tail,
 events=newest::target::tail /\E.effect_ex_token target=Some id /\
 forall seed value,replay(target::tail)=Some(seed,value) ->
 Store.acc 41912%num(C.current_values(V.view_state view))=C.fit(Fuint 64)value.
Proof.
 move=>History Slot.
 have[newest[target[tail[Events[Owner[NoReset[Data[Delay[Instruction Valid]]]]]]]]]:=
 T.checker_effect_state choices cycle states tokens origin events previous inputs view id History Slot.
 exists newest,target,tail. split;first exact Events. split;first exact Owner.
 move=>seed value Saved.
 have[state[Root[Latest Links]]]:=T.history_timeline choices cycle states tokens origin events History.
 have AllData:=T.history_data_contract choices cycle states tokens origin events History.
 have AllReset:=history_reset_contract choices cycle states tokens origin events History.
 rewrite Events in Links,AllData,AllReset.
 have TailLinks:=proj2 Links.
 have Recovered:=replay_sound(target::tail)TailLinks(List.Forall_inv_tail AllData)(List.Forall_inv_tail AllReset)target tail seed value Logic.eq_refl Saved.
 by rewrite Delay Recovered.
Qed.
Lemma replay_source events seed value:
 replay events=Some(seed,value) ->
 (seed=None /\ exists anchor,List.In anchor events /\ E.effect_reset anchor=true) \/
 (exists anchor,List.In anchor events /\ E.effect_reset anchor=false /\
 E.effect_write anchor=true /\ E.effect_ex_token anchor=seed).
Proof.
 revert seed value. induction events as[|e rest IH];intros seed value;first discriminate.
 cbn[replay]. case Reset:(E.effect_reset e).
 - move=>[= Owner Value]. left. split;first by symmetry.
   exists e. split;[left;reflexivity|exact Reset].
 - case Write:(E.effect_write e).
   + move=>[= Owner Value]. right. exists e. split;first by left.
     split;first exact Reset. split;[exact Write|exact Owner].
   + case Saved:(replay rest)=>[[source word]|];last discriminate.
     move=>[= Owner Value].
     have Cases:=IH source word Saved.
     rewrite Owner in Cases.
     destruct Cases as[[Seed[anchor[Member ResetAnchor]]]|[anchor[Member[ResetAnchor[WriteAnchor Token]]]]].
     * left. split;first exact Seed. exists anchor. split;[right;exact Member|exact ResetAnchor].
     * right. exists anchor. split;first by right.
       split;first exact ResetAnchor. split;assumption.
Qed.
Theorem actual_replay_owned_origin choices cycle states tokens origin events id value:
 H.history choices cycle states tokens origin events ->replay events=Some(Some id,value) ->
 exists anchor,List.In anchor events /\ E.effect_write anchor=true /\
 E.effect_ex_token anchor=Some id /\
 E.effect_ex_instruction anchor=C.fit(Fuint 64)(origin id).
Proof.
 move=>History Saved.
 have Cases:=replay_source events(Some id)value Saved.
 destruct Cases as[[Impossible _]|[anchor[Member[NoReset[Write Owner]]]]];first discriminate Impossible.
 have[_ Word]:=H.events_keep_origins choices cycle states tokens origin events History anchor Member id Owner.
 exists anchor. split;first exact Member. split;first exact Write. split;assumption.
Qed.
Print Assumptions actual_current_replayed.
Print Assumptions actual_checker_replayed.
End MisaOwnerLedgerReplay.
