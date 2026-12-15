From Coq Require Import List Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require NutCoreModel CSRReplayRuntimeChecks.
Module CSRReplayFullKnownCoverage.
Lemma complete_targets choices phase path modules memories reads child st store types children next_store next_types produced next_children :
 CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.action_kind st = true ->
 LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child st store types children = Some (next_store,next_types,produced,next_children) ->
 LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets st = produced.
Proof.
 destruct st; cbn [CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.action_kind LoFormalCircuit.LoFormalCircuit.settle_action LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets]; intros Kind Step; try discriminate.
 all: repeat match type of Step with | context [match ?test with _ => _ end] => destruct test eqn:?; try discriminate end.
 all: inversion Step; reflexivity.
Qed.
Lemma history_covers choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children :
 LoFormalNodeEquations.LoFormalNodeEquations.settlement_history choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children ->
 all CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.action_kind todo = true ->
 List.incl known final_known /\
 (forall action, List.In action todo -> List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets action) final_known).
Proof.
 intro History. induction History as [known store types children|todo known store types children chosen rest next_store next_types produced next_children executed final_store final_types final_known final_children Pick Step History IH]; intro Kinds.
 - split; first exact (List.incl_refl _). intros action Impossible. contradiction.
 - have [ChosenKind RestKind]:=LoFormalExecutionFacts.LoFormalExecutionFacts.choose_action_all _ _ _ _ _ Kinds Pick.
   have [Known Covered]:=IH RestKind. split.
   + intros id Member. apply Known. apply List.in_or_app. right. exact Member.
   + intros action Member id Target.
     have Order:=LoFormalNodeEquations.LoFormalNodeEquations.choose_action_permutation todo known chosen rest Pick.
     have InChosen : List.In action (chosen::rest) := Permutation_in action Order Member.
     destruct InChosen as [Equal|InRest].
     * subst action. apply Known. apply List.in_or_app. left.
       have Produced:=complete_targets choices phase path modules memories reads child chosen store types children next_store next_types produced next_children ChosenKind Step.
       rewrite <- Produced. exact Target.
     * exact (Covered action InRest id Target).
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts.
Theorem actual_settle_covers choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children :
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) known store types children = Some (final_store,final_types,final_known,final_children) ->
 List.incl known final_known /\
 (forall action, List.In action (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets action) final_known).
Proof.
 intro Run.
 have [executed History]:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history choices phase path modules memories reads child fuel _ known store types children final_store final_types final_known final_children Run.
 exact (history_covers choices phase path modules memories reads child _ known store types children executed final_store final_types final_known final_children History CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.actual_pending_kinds).
Qed.
Print Assumptions actual_settle_covers.
End CSRReplayFullKnownCoverage.
