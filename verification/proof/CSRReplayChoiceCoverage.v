From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import LoFormalExecutionFacts.
From NutProof Require FastLoSegments CSRReplayChoiceFacts CSRReplayReadyOrder.
Module CSRReplayChoiceCoverage.
Lemma after_choice code order seed remaining known cache chosen rest produced :
 FastLoSegments.indexed_choose code remaining cache = Some (chosen,rest) ->
 List.incl seed known -> List.incl remaining order ->
 (forall id, List.In id order -> ~ List.In id remaining ->
  List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code id)) known) ->
 produced = LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code chosen) ->
 List.incl seed (produced++known) /\ List.incl rest order /\
 (forall id, List.In id order -> ~ List.In id rest ->
  List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code id)) (produced++known)).
Proof.
 move=>Pick Seed Included Covered Targets.
 have [Chosen [Ready [Length Members]]]:=CSRReplayChoiceFacts.CSRReplayChoiceFacts.chosen_facts code remaining cache chosen rest Pick.
 split.
 - intros id Member. apply List.in_or_app. right. exact (Seed id Member).
 - split.
   + intros id Member. apply Included. apply (proj2 (Members id)). right. exact Member.
   + intros id Ordered Absent target Target.
     case Equal:(id == chosen).
     * move/eqP:Equal=>Equal. subst id. apply List.in_or_app. left. rewrite Targets. exact Target.
     * apply List.in_or_app. right. apply (Covered id Ordered); last exact Target.
       intro Member. apply (proj1 (Members id)) in Member. destruct Member as [Same|Member].
       -- subst id. rewrite eqxx in Equal. discriminate.
       -- exact (Absent Member).
Qed.
Print Assumptions after_choice.
End CSRReplayChoiceCoverage.
