From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceIMCSRGuardExclusion MisaReferenceClockEffects MisaReferenceInitialValue MisaInitialRegisterSeeds MisaOldStateFeedback ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone EXWBCheckerTokenHistory EXWBCheckerTokenStep.
Module MisaIMReferenceHistory.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.
(* This is the actual token execution, strengthened only by the requested IM
   opcode domain on evaluated source views. Idle views use instruction-valid,
   regardless of any stale raw CSR pattern. The Boolean records real resets. *)
Inductive history(choices:F.invalid_choices):nat->C.circuit_state->T.tokens->bool->Prop:=
| first:forall reset_inputs initial k inputs states(view:V.edge_view choices(F.Cycle k)initial inputs states),
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 R.eval_module choices(F.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states H.empty_tokens false
| next:forall k older i0 s0 i1 s1 tokens seen
 (before:V.edge_view choices(F.Cycle k)older i0 s0)
 (after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens seen ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 G.im_or_idle before ->
 history choices k.+1 s1(T.advance_tokens k(A.lane_store before)tokens)
 (seen || ~~is_zero(Store.acc 8902%num(A.lane_store before))).
Theorem actual_token_history choices k states tokens seen:
 history choices k states tokens seen ->H.token_history choices k states tokens.
Proof.
 move=>History. induction History as[reset_inputs initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens seen before after Past IH Eval IM].
 - exact(H.history_first choices reset_inputs initial k inputs states view Init Eval).
 - exact(H.history_next choices k older i0 s0 i1 s1 tokens before after IH Eval).
Qed.
Theorem actual_c_bit choices k states tokens seen:
 history choices k states tokens seen ->
 exists state,C.state_at[::]states=Some state /\extract 2 2(Store.acc 9697%num(C.current_values state))=[::seen].
Proof.
 move=>History. induction History as[reset_inputs initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens seen before after Past IH Eval IM].
 - exists(V.view_state view). split;first exact(V.view_root view).
   rewrite(MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.first_reference choices reset_inputs initial(F.Cycle k)inputs states view Init). reflexivity.
 - have[state[Root CBit]]:=IH. rewrite(V.view_root before)in Root.
   injection Root as Same. subst state.
   exists(V.view_state after). split;first exact(V.view_root after).
   rewrite(MisaOldStateFeedback.MisaOldStateFeedback.adjacent_reference choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 before after)
    (MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next before)(G.actual_no_choice before IM).
   case Reset:(is_zero(Store.acc 8902%num(A.lane_store before)));
    cbn[negb];rewrite ?orbF ?orbT.
   + rewrite P.fit_uint_low(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact CBit.
   + reflexivity.
Qed.
Theorem reset_seen_c_enabled choices k states tokens previous inputs
 (view:V.edge_view choices(F.Cycle k)previous inputs states):
 history choices k states tokens true ->extract 2 2(Store.acc 14662%num(A.lane_store view))=[::true].
Proof.
 move=>History. have[state[Root CBit]]:=actual_c_bit choices k states tokens true History.
 rewrite(V.view_root view)in Root. injection Root as Same. subst state.
 rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old view)P.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact CBit.
Qed.
Print Assumptions reset_seen_c_enabled.
End MisaIMReferenceHistory.
