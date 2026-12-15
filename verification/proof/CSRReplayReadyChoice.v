From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts.
From NutProof Require FastLoEvaluation FastLoSegments CSRReplayReadyOrder.
Module CSRReplayReadyChoice.
Local Opaque FastLoEvaluation.fast_action_ready.
Lemma indexed_choose_has_ready code ids cache : forall id,
 List.In id ids -> FastLoEvaluation.fast_action_ready (code id) cache = true ->
 exists chosen rest, FastLoSegments.indexed_choose code ids cache = Some (chosen,rest).
Proof.
 induction ids as [|head tail IH]; intros id Member Ready; first contradiction.
 case Head:(FastLoEvaluation.fast_action_ready (code head) cache).
 - exists head,tail. cbn [FastLoSegments.indexed_choose]. rewrite Head. reflexivity.
 - destruct Member as [Equal|Member].
   + subst id. rewrite Head in Ready. discriminate.
   + have [chosen [rest Pick]]:=IH id Member Ready.
     exists chosen,(head::rest). cbn [FastLoSegments.indexed_choose]. rewrite Head Pick. reflexivity.
Qed.
Theorem original_choice_available code order seed remaining known cache :
 CSRReplayReadyOrder.CSRReplayReadyOrder.ready_order code order seed ->
 List.incl seed known -> List.incl remaining order -> remaining <> [::] ->
 (forall id, List.In id order -> ~ List.In id remaining ->
  List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code id)) known) ->
 FastLoEvaluation.known_cache_agrees known cache ->
 exists chosen rest, FastLoSegments.indexed_choose code remaining cache = Some (chosen,rest).
Proof.
 move=>Order Seed Included Nonempty Covered Cache.
 have [id [Member Ready]]:=CSRReplayReadyOrder.CSRReplayReadyOrder.ready_order_progress
  code order seed remaining known Order Seed Included Nonempty Covered.
 apply (indexed_choose_has_ready code remaining cache id Member).
 rewrite (FastLoEvaluation.fast_action_ready_correct (code id) known cache Cache). exact Ready.
Qed.
Print Assumptions indexed_choose_has_ready.
Print Assumptions original_choice_available.
End CSRReplayReadyChoice.
