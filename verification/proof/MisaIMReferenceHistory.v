From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceIMCSRGuardExclusion MisaReferenceClockEffects MisaReferenceInitialValue MisaInitialRegisterSeeds MisaOldStateFeedback ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone EXWBCheckerTokenStep.
Module MisaIMReferenceHistory.
(* This is the actual token execution, strengthened only by the requested IM
   opcode domain on evaluated source views. Idle views use instruction-valid,
   regardless of any stale raw CSR pattern. The Boolean records real resets. *)
Inductive history(choices:LoFormalExpr.LoFormalExpr.invalid_choices):nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->bool->Prop:=
| first:forall reset_inputs initial k inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states (EXWBCheckerTokenStep.EXWBCheckerTokenStep.Tokens None None None) false
| next:forall k older i0 s0 i1 s1 tokens seen
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens seen ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_or_idle before ->
 history choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)
 (seen || ~~is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store before))).
Theorem actual_c_bit choices k states tokens seen:
 history choices k states tokens seen ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\extract 2 2(Store.acc 9697%num(LoCircuit.LoCircuit.current_values state))=[::seen].
Proof.
 move=>History. induction History as[reset_inputs initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens seen before after Past IH Eval IM].
 - exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   rewrite(MisaInitialRegisterSeeds.MisaInitialRegisterSeeds.first_reference choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Init). reflexivity.
 - have[state[Root CBit]]:=IH. rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)in Root.
   injection Root as Same. subst state.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state after). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
   rewrite(MisaOldStateFeedback.MisaOldStateFeedback.adjacent_reference choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after)
    (MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next before)(ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.actual_no_choice before IM).
   case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));
    cbn[negb];rewrite ?orbF ?orbT.
   + rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact CBit.
   + reflexivity.
Qed.
Theorem reset_seen_c_enabled choices k states tokens previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k states tokens true ->extract 2 2(Store.acc 14662%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true].
Proof.
 move=>History. have[state[Root CBit]]:=actual_c_bit choices k states tokens true History.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact CBit.
Qed.
Print Assumptions reset_seen_c_enabled.
End MisaIMReferenceHistory.
