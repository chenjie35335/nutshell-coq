From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From NutProof Require FastLoEvaluation FastLoSegments.
Module CSRReplayChoiceFacts.
Local Opaque FastLoEvaluation.fast_action_ready.
Lemma chosen_facts code ids cache : forall chosen rest,
 FastLoSegments.indexed_choose code ids cache = Some (chosen,rest) ->
 List.In chosen ids /\ FastLoEvaluation.fast_action_ready (code chosen) cache = true /\
 size ids = S (size rest) /\
 (forall id, List.In id ids <-> id = chosen \/ List.In id rest).
Proof.
 induction ids as [|head tail IH]; intros chosen rest Pick; first discriminate.
 cbn [FastLoSegments.indexed_choose] in Pick.
 case Ready:(FastLoEvaluation.fast_action_ready (code head) cache) in Pick.
 - injection Pick as Chosen Rest. subst chosen rest.
   split; first (left; reflexivity). split; first exact Ready.
   split; first reflexivity. intro id. cbn. split.
   + intros [Equal|Member]; [left; symmetry; exact Equal|right; exact Member].
   + intros [Equal|Member]; [left; symmetry; exact Equal|right; exact Member].
 - case Tail:(FastLoSegments.indexed_choose code tail cache)=>[[picked remaining]|] in Pick; last discriminate.
   injection Pick as Chosen Rest. subst chosen rest.
   have [Member [Selected [Length Covered]]]:=IH picked remaining Tail.
   split; first (right; exact Member). split; first exact Selected.
   split; first (cbn; rewrite Length; reflexivity).
   intro id. cbn. rewrite Covered. tauto.
Qed.
Print Assumptions chosen_facts.
End CSRReplayChoiceFacts.
