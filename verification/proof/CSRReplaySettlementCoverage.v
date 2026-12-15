From Coq Require Import List Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
Module CSRReplaySettlementCoverage.
Lemma history_covers choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children :
 LoFormalNodeEquations.LoFormalNodeEquations.settlement_history choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children ->
 List.incl known final_known /\
 (forall sink body, List.In (@Sfcnct VarOrder.T sink body) todo -> List.In sink final_known).
Proof.
 intro History. induction History as [known store types children|todo known store types children chosen rest next_store next_types produced next_children executed final_store final_types final_known final_children Pick Step History IH].
 - split; first exact (List.incl_refl _). intros sink body Impossible. contradiction.
 - destruct IH as [Known Covered]. split.
   + intros id Member. apply Known. apply List.in_or_app. right. exact Member.
   + intros sink body Member.
     have Order:=LoFormalNodeEquations.LoFormalNodeEquations.choose_action_permutation todo known chosen rest Pick.
     have InChosen : List.In (@Sfcnct VarOrder.T sink body) (chosen::rest) := Permutation_in _ Order Member.
     destruct InChosen as [Equal|InRest].
     * subst chosen. apply Known. apply List.in_or_app. left.
       cbn [LoFormalCircuit.LoFormalCircuit.settle_action] in Step.
       case Lookup:(TE.find sink types)=>[typ|] in Step; last discriminate.
       case Value:(LoFormalExpr.LoFormalExpr.formal_value choices phase path (LoFormalExpr.LoFormalExpr.ConnectionBody sink) body store types)=>[word|] in Step; last discriminate.
       injection Step as Store Types Produced Children. subst produced. left. reflexivity.
     * exact (Covered sink body InRest).
Qed.
Theorem settle_covers choices phase path modules memories reads child fuel todo known store types children final_store final_types final_known final_children :
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel todo known store types children = Some (final_store,final_types,final_known,final_children) ->
 List.incl known final_known /\
 (forall sink body, List.In (@Sfcnct VarOrder.T sink body) todo -> List.In sink final_known).
Proof.
 intro Run.
 have [executed History]:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history choices phase path modules memories reads child fuel todo known store types children final_store final_types final_known final_children Run.
 exact (history_covers choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children History).
Qed.
Print Assumptions settle_covers.
End CSRReplaySettlementCoverage.
