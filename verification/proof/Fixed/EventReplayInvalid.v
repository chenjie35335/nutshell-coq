From Coq Require Import List ZArith Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalSnapshots.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot.
Module EventReplayInvalid.
Import LoFormalNodeEquations.LoFormalNodeEquations.
Lemma history choices phase path modules memories reads child todo known store types children
 executed final_store final_types final_known final_children :
 settlement_history choices phase path modules memories reads child todo known store types children
   executed final_store final_types final_known final_children ->
 List.NoDup (pending_targets todo) ->targets_disjoint_known todo known ->
 forall sink,List.In (@Sinvalid VarOrder.T sink) todo ->
 F.choose_value choices phase path (F.SinkSite sink) (TE.vtyp sink final_types)=Some (Store.acc sink final_store).
Proof.
 move=> History. induction History.
 - contradiction.
 move=> Unique Disjoint sink Member.
 have [UniqueRest [DisjointRest Separate]]:
   List.NoDup (pending_targets rest) /\ targets_disjoint_known rest (newly_known ++ known) /\
   (forall identifier,List.In identifier (E.action_targets chosen) ->
      ~List.In identifier (pending_targets rest)).
 { eapply chosen_preserves_pending_invariant;eassumption. }
 have Order:Permutation todo (chosen::rest) by eapply choose_action_permutation;exact H.
 have SelectedOrRest:List.In (@Sinvalid VarOrder.T sink) (chosen::rest) by eapply Permutation_in;eassumption.
 destruct SelectedOrRest as [Selected|InRest];last exact (IHHistory UniqueRest DisjointRest sink InRest).
 subst chosen. cbn [R.settle_action] in H0.
 case SinkFind:(TE.find sink types)=>[typ|] in H0;last discriminate.
 case Value:(F.choose_value choices phase path (F.SinkSite sink) typ)=>[word|] in H0;last discriminate.
 inversion H0;subst next_store next_types newly_known next_children.
 have SinkAbsent:~List.In sink (pending_targets rest) by apply Separate;left.
 have Outside:=outside_targets_from_absent _ _ SinkAbsent.
 have T:TE.vtyp sink final_types=typ.
 { unfold TE.vtyp. rewrite (history_type_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
   by rewrite SinkFind. }
 rewrite T Value (history_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
 f_equal. symmetry. apply Store.acc_upd_eq. exact: eqxx.
Qed.
Theorem actual choices phase path modules memories reads child fuel
 todo known store types children final_store final_types final_known final_children :
 R.settle choices phase path modules memories reads child fuel todo known store types children =
   Some (final_store,final_types,final_known,final_children) ->
 List.NoDup (pending_targets todo) ->targets_disjoint_known todo known ->
 forall sink,List.In (@Sinvalid VarOrder.T sink) todo ->
 F.choose_value choices phase path (F.SinkSite sink) (TE.vtyp sink final_types)=Some (Store.acc sink final_store).
Proof.
 move=> Run Unique Disjoint sink Member.
 have [executed History]:exists executed,
   settlement_history choices phase path modules memories reads child todo known store types
    children executed final_store final_types final_known final_children.
 { eapply successful_settle_history. exact Run. }
 eapply history;eassumption.
Qed.
Print Assumptions actual.
End EventReplayInvalid.
