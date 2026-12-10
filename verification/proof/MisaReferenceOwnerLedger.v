From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceClockEffects MisaReferenceActualChoice MisaJointEffectHistory MisaPendingEffect MisaPhysicalTimeline MisaOwnerLedgerReplay MisaOldStateFeedback MisaReferenceInitialValue MscratchPendingEffect MscratchPhysicalTimeline.
Module MisaReferenceOwnerLedger.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module H:=MisaJointEffectHistory.MisaJointEffectHistory.
Module X:=MisaPendingEffect.MisaPendingEffect.
Module T:=MisaPhysicalTimeline.MisaPhysicalTimeline.
Module L:=MscratchPhysicalTimeline.MscratchPhysicalTimeline.
Module R:=MisaOwnerLedgerReplay.MisaOwnerLedgerReplay.
Module F:=MisaReferenceClockEffects.MisaReferenceClockEffects.
Module Q:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module S:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module W:=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.
Module I:=MisaReferenceInitialValue.MisaReferenceInitialValue.
(* The common effect format is reused algebraically. Here effect_ex_token
   labels the consuming CHECKER owner, never the current DUT EX owner. *)
Definition actual_effect {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) cycle tokens:E.effect:=
 let store:=A.lane_store view in
 let selected:=Q.choice_10205 store in
 let data:=Q.payload store selected in
 E.Effect cycle(S.checker_token tokens)(S.wb_token tokens)(S.checker_token tokens)
 (Store.acc 9773%num store)(Store.acc 9773%num store)(Store.acc 15513%num store)
 data data false false(~~is_zero(Store.acc 8902%num store))
 (match selected with Some _=>true|None=>false end)
 (Store.acc 9697%num store)(Store.acc 9697%num(C.next_registers(V.view_state view)))[::].
Lemma actual_contract {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) cycle tokens:
 T.data_contract(actual_effect view cycle tokens) /\R.reset_contract(actual_effect view cycle tokens).
Proof.
 split.
 - unfold T.data_contract,actual_effect. cbn[E.effect_reset E.effect_new E.effect_write E.effect_wdata E.effect_old].
   move=>Reset. have Clear:is_zero(Store.acc 8902%num(A.lane_store view))=true.
   { case Zero:(is_zero(Store.acc 8902%num(A.lane_store view)));first reflexivity. by rewrite Zero in Reset. }
   rewrite(F.actual_next view)Clear.
   by case Choice:(Q.choice_10205(A.lane_store view)).
 - unfold R.reset_contract,actual_effect. cbn[E.effect_reset E.effect_new].
   move=>Reset. have Active:is_zero(Store.acc 8902%num(A.lane_store view))=false.
   { case Zero:(is_zero(Store.acc 8902%num(A.lane_store view)));last reflexivity. by rewrite Zero in Reset. }
   by rewrite(F.actual_next view)Active.
Qed.
(* Each constructor appends BOTH physical ledgers from the very same views,
   evaluation and token transition. No two independently chosen histories. *)
Inductive history(choices:LoFormalExpr.LoFormalExpr.invalid_choices):
 nat->C.circuit_state->S.tokens->(nat->bits)->seq E.effect->seq E.effect->Prop:=
| first:forall initial_inputs initial k inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>[::])[::][::]
| advance:forall k older i0 s0 i1 s1 tokens origin dut reference
 (v0:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens origin dut reference ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 history choices k.+1 s1(S.advance_tokens k(A.lane_store v0)tokens)(W.record_issue k(A.lane_store v0)origin)
 (X.actual_effect v0 k(S.ex_token tokens)(S.wb_token tokens)(S.checker_token tokens)::dut)
 (actual_effect v0 k tokens::reference).
Theorem from_actual_dut choices cycle states tokens origin dut:
 H.history choices cycle states tokens origin dut ->
 exists reference,history choices cycle states tokens origin dut reference.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin dut v0 v1 History IH Evaluate].
 - exists[::]. exact(first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - have[reference Joint]:=IH. exists(actual_effect v0 k tokens::reference).
   exact(advance choices k older i0 s0 i1 s1 tokens origin dut reference v0 v1 Joint Evaluate).
Qed.
Theorem projects_dut choices cycle states tokens origin dut reference:
 history choices cycle states tokens origin dut reference ->H.history choices cycle states tokens origin dut.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin dut reference v0 v1 History IH Evaluate].
 - exact(H.first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(H.advance choices k older i0 s0 i1 s1 tokens origin dut v0 v1 IH Evaluate).
Qed.
Lemma actual_write_consumer choices cycle states tokens origin dut reference previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states):
 history choices cycle states tokens origin dut reference ->
 E.effect_write(actual_effect view cycle tokens)=true ->
 exists id,S.checker_token tokens=Some id /\
 E.effect_ex_token(actual_effect view cycle tokens)=Some id /\
 E.effect_ex_instruction(actual_effect view cycle tokens)=W.checker_word(origin id).
Proof.
 move=>History Active.
 have Joint:=projects_dut choices cycle states tokens origin dut reference History.
 change(match Q.choice_10205(A.lane_store view)with Some _=>true|None=>false end=true)in Active.
 case Choice:(Q.choice_10205(A.lane_store view))=>[op|]in Active;last discriminate Active.
 have Valid:=F.selected_checker_valid(A.lane_store view)op Choice.
 have[state[Root Validity]]:=T.history_slot_validity choices cycle states tokens origin dut Joint.
 rewrite(V.view_root view)in Root. have Same:=Some_inj Root. subst state.
 have Check:=proj2(proj2 Validity).
 unfold S.active in Check. rewrite Valid in Check.
 case Slot:(S.checker_token tokens)=>[id|]in Check;last discriminate Check.
 have[state[PayloadRoot Payload]]:=H.payload choices cycle states tokens origin dut Joint.
 rewrite(V.view_root view)in PayloadRoot. have PayloadSame:=Some_inj PayloadRoot. subst state.
 have Word:=proj2(proj2 Payload)id Slot.
 exists id. split;first exact Slot. split;first exact Slot. exact Word.
Qed.
Definition latest(store:Store.t)(events:seq E.effect):Prop:=
 match events with e::_=>Store.acc 9697%num store=E.effect_new e|_=>True end.
Theorem history_facts choices cycle states tokens origin dut reference:
 history choices cycle states tokens origin dut reference ->
 exists state,C.state_at[::]states=Some state /\latest(C.current_values state)reference /\
 L.linked reference /\List.Forall T.data_contract reference /\List.Forall R.reset_contract reference.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin dut reference v0 v1 History IH Evaluate].
 - exists(V.view_state view). split;first exact(V.view_root view).
   split;first exact Logic.I. split;first exact Logic.I. split;constructor.
 - have[state[Root[Latest[Links[Data Reset]]]]]:=IH.
   rewrite(V.view_root v0)in Root. have Same:=Some_inj Root. subst state.
   have[NewData NewReset]:=actual_contract v0 k tokens.
   exists(V.view_state v1). split;first exact(V.view_root v1).
   split.
   + exact(MisaOldStateFeedback.MisaOldStateFeedback.adjacent_reference choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1).
   + split.
     * destruct reference as[|old tail];first exact Logic.I. split;[exact Latest|exact Links].
     * split;constructor;assumption.
Qed.
Theorem current_replayed choices cycle states tokens origin dut reference previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states)seed value:
 history choices cycle states tokens origin dut reference ->R.replay reference=Some(seed,value) ->
 Store.acc 9697%num(A.lane_store view)=value /\Store.acc 14662%num(A.lane_store view)=C.fit(Fuint 64)value.
Proof.
 move=>History Saved.
 have[state[Root[Latest[Links[Data Reset]]]]]:=history_facts choices cycle states tokens origin dut reference History.
 rewrite(V.view_root view)in Root. have Same:=Some_inj Root. subst state.
 destruct reference as[|e tail];first discriminate Saved.
 have Recovered:=R.replay_sound(e::tail)Links Data Reset e tail seed value Logic.eq_refl Saved.
 have Current:Store.acc 9697%num(A.lane_store view)=value by rewrite Latest Recovered.
 split;first exact Current. by rewrite(F.actual_old view)Current.
Qed.
Print Assumptions from_actual_dut.
Print Assumptions history_facts.
Print Assumptions current_replayed.
End MisaReferenceOwnerLedger.
