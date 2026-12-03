From Coq Require Import List ZArith Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalSnapshots.
Module X0ConnectionEquations.
Import LoFormalNodeEquations.LoFormalNodeEquations.
Definition final_connection_equation choices phase path types store sink body : Prop :=
 exists word, F.formal_value choices phase path (F.ConnectionBody sink) body store types = Some word /\
 Store.acc sink store = C.fit (TE.vtyp sink types) word.
Lemma history_final_connection_equations choices phase path modules memories reads child todo known store
  types children executed final_store final_types final_known final_children :
  settlement_history choices phase path modules memories reads child todo known store types children
    executed final_store final_types final_known final_children ->
  List.NoDup (pending_targets todo) -> targets_disjoint_known todo known ->
  forall sink body, List.In (@Sfcnct VarOrder.T sink body) todo ->
    final_connection_equation choices phase path final_types final_store sink body.
Proof.
  move=> History. induction History.
  - contradiction.
  - move=> Unique Disjoint sink body Member.
    have [UniqueRest [DisjointRest Separate]] :
      List.NoDup (pending_targets rest) /\
      targets_disjoint_known rest (newly_known ++ known) /\
      (forall identifier, List.In identifier (E.action_targets chosen) ->
        ~ List.In identifier (pending_targets rest)).
    { eapply chosen_preserves_pending_invariant; eassumption. }
    have Order : Permutation todo (chosen::rest).
    { eapply choose_action_permutation. exact H. }
    have SelectedOrRest : List.In (@Sfcnct VarOrder.T sink body) (chosen::rest).
    { eapply Permutation_in; eassumption. }
    destruct SelectedOrRest as [Selected|InRest].
    + subst chosen.
      have Ready : C.ready body known = true.
      { eapply choose_action_ready in H. exact H. }
      cbn [R.settle_action] in H0.
      case SinkFind: (TE.find sink types) => [sink_type|] in H0; last discriminate.
      case Value: (F.formal_value choices phase path (F.ConnectionBody sink) body store types)
        => [word|] in H0; last discriminate.
      inversion H0; subst next_store next_types newly_known next_children.
      have SinkAbsent : ~ List.In sink (pending_targets rest).
      { apply Separate. by left. }
      have SinkOutside := outside_targets_from_absent _ _ SinkAbsent.
      have SinkValue : Store.acc sink final_store = C.fit sink_type word.
      { rewrite (history_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History SinkOutside).
        apply Store.acc_upd_eq. exact: eqxx. }
      have SinkType : TE.vtyp sink final_types = sink_type.
      { unfold TE.vtyp.
        rewrite (history_type_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History SinkOutside).
        by rewrite SinkFind. }
      have ReadStable identifier : List.In identifier (C.refs body) ->
        Store.acc identifier store = Store.acc identifier final_store /\
        TE.vtyp identifier types = TE.vtyp identifier final_types.
      { move=> Reference.
        have Known : List.In identifier known.
        { apply mem_to_list_in.
          exact (all_list_member VarOrder.T (fun v => v \in known)
            (C.refs body) identifier Ready Reference). }
        have Different : identifier != sink.
        { apply/negP => /eqP Equal. subst identifier.
          apply (Disjoint sink); [|exact Known].
          have TargetsOrder : Permutation (pending_targets todo)
            (E.action_targets (@Sfcnct VarOrder.T sink body) ++ pending_targets rest).
          { eapply choose_action_targets_permutation. exact H. }
          eapply Permutation_in; [apply Permutation_sym; exact TargetsOrder|].
          apply List.in_or_app. left. by left. }
        have Outside : all (E.outside_targets identifier) rest.
        { apply outside_targets_from_absent. move=> Remaining.
          apply (DisjointRest identifier Remaining). apply List.in_or_app. by right. }
        split; symmetry.
        - rewrite (history_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
          exact (Store.acc_upd_neq Different).
        - unfold TE.vtyp.
          rewrite (history_type_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
          reflexivity. }
      have StoreAgreement : agree_on (C.refs body)
        (fun v => Store.acc v store) (fun v => Store.acc v final_store).
      { move=> identifier Reference. exact (proj1 (ReadStable identifier Reference)). }
      have TypeAgreement : agree_on (C.refs body)
        (fun v => TE.vtyp v types) (fun v => TE.vtyp v final_types).
      { move=> identifier Reference. exact (proj2 (ReadStable identifier Reference)). }
      have BodyType := expression_type_locality body _ _ TypeAgreement.
      have BodyValue := expression_value_locality body choices phase path (F.ConnectionBody sink)
        [::] store final_store types final_types StoreAgreement TypeAgreement.
      exists word. split.
      * unfold F.formal_value in *. by rewrite -BodyValue Value.
      * by rewrite SinkType.
    + exact (IHHistory UniqueRest DisjointRest sink body InRest).
Qed.

Corollary successful_settle_connection_equations choices phase path modules memories reads child fuel
  todo known store types children final_store final_types final_known final_children :
  R.settle choices phase path modules memories reads child fuel todo known store types children =
    Some (final_store,final_types,final_known,final_children) ->
  List.NoDup (pending_targets todo) -> targets_disjoint_known todo known ->
  forall sink body, List.In (@Sfcnct VarOrder.T sink body) todo ->
    final_connection_equation choices phase path final_types final_store sink body.
Proof.
  move=> Run Unique Disjoint sink body Member.
  have [executed History] : exists executed,
    settlement_history choices phase path modules memories reads child todo known store types
      children executed final_store final_types final_known final_children.
  { eapply successful_settle_history. exact Run. }
  eapply history_final_connection_equations; eassumption.
Qed.


Lemma eval_module_connection_equations choices phase fuel modules module_id path previous inputs resetting
  states ports statements :
  C.find_module module_id modules = Some (@FInmod VarOrder.T module_id ports statements) ->
  R.eval_module choices phase fuel modules module_id path previous inputs resetting = Some states ->
  List.NoDup (pending_targets (C.pending statements)) ->
  targets_disjoint_known (C.pending statements) (map fst inputs ++ C.reg_ids statements) ->
  exists state final_types,
    C.state_at path states = Some state /\
    forall sink body, List.In (@Sfcnct VarOrder.T sink body) (C.pending statements) ->
      final_connection_equation choices phase path final_types (C.current_values state) sink body.
Proof.
  move=> Lookup Run Unique Disjoint.
  have [state [Root Snapshot]] : exists state,
    C.state_at path states = Some state /\
      LoFormalSnapshots.LoFormalSnapshots.settlement_snapshot choices phase fuel modules module_id path previous inputs resetting state.
  { eapply LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot. exact Run. }
  destruct Snapshot as [actual_ports [actual_statements [initial_store [initial_regs
    [final_types [final_known [children [Actual [Initialize Settle]]]]]]]]].
  rewrite Lookup in Actual. inversion Actual; subst actual_ports actual_statements.
  exists state,final_types. split; [exact Root|].
  move=> sink body Member.
  eapply successful_settle_connection_equations; eassumption.
Qed.


Definition type_node_outside (identifier : VarOrder.T) (st : C.stmt) : bool :=
 match st with Snode sink _ => identifier != sink | _ => true end.
Lemma x0_settle_action_type_frame choices phase path ms mm reads child st store types children
 final_store final_types newly_known final_children identifier :
 R.settle_action choices phase path ms mm reads child st store types children =
 Some (final_store,final_types,newly_known,final_children) ->
 type_node_outside identifier st = true ->
 TE.find identifier final_types = TE.find identifier types.
Proof.
 destruct st; cbn [R.settle_action]; try discriminate.
 all: intro Run; cbn [type_node_outside].
 all: repeat match type of Run with
 | context [match ?test with _ => _ end] =>
 let Branch := fresh "Branch" in destruct test eqn:Branch; try discriminate
 end.
 all: inversion Run; subst; intro Outside; try reflexivity.
 apply TE.Lemmas.find_add_neq. exact (negP Outside).
Qed.

Lemma x0_settle_type_frame choices phase path ms mm reads child fuel :
 forall todo known store types children final_store final_types final_known final_children identifier,
 R.settle choices phase path ms mm reads child fuel todo known store types children =
 Some (final_store,final_types,final_known,final_children) ->
 all (type_node_outside identifier) todo = true ->
 TE.find identifier final_types = TE.find identifier types.
Proof.
 elim: fuel => [|fuel IH] todo known store types children final_store final_types
 final_known final_children identifier.
 - case: todo => [|head tail] /=; last discriminate.
   by move=> Run; inversion Run; subst.
 - case Todo: todo => [|head tail].
   + cbn [R.settle]. by move=> Run; inversion Run; subst.
   + rewrite E.settle_nonempty.
     case Pick: (C.choose_action (head::tail) known) => [[chosen rest]|] //.
     case Step: (R.settle_action choices phase path ms mm reads child chosen store types children)
     => [[[[next_store next_types] newly_known] next_children]|] //.
     move=> Run Outside.
     have [Chosen Remaining] : type_node_outside identifier chosen = true /\
       all (type_node_outside identifier) rest = true.
     { eapply E.choose_action_all; eassumption. }
     rewrite (IH _ _ _ _ _ _ _ _ _ _ Run Remaining).
     eapply x0_settle_action_type_frame; eassumption.
Qed.




Print Assumptions x0_settle_type_frame.
Print Assumptions eval_module_connection_equations.
Print Assumptions history_final_connection_equations.
Print Assumptions successful_settle_connection_equations.
End X0ConnectionEquations.
