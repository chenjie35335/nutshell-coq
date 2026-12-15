From Coq Require Import List ZArith Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
Module LoSettledMemorySnapshot.




(* The old RAM snapshot is the one supplied to settlement. Every reader output
   and every already-known input is transported to the final settled store. *)
Theorem history_memory_snapshot choices phase path modules memories reads child todo known store
 types children executed final_store final_types final_known final_children :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.settlement_history choices phase path modules memories reads child todo known store types children
 executed final_store final_types final_known final_children ->
 List.NoDup (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets todo) -> firrtl.LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known todo known ->
 forall mem, List.In (@Smem VarOrder.T mem) todo ->
 exists at_known at_store loaded,
 firrtl.LoCircuit.LoCircuit.read_ready mem at_known = true /\
 firrtl.LoCircuit.LoCircuit.load_reads (reader mem) mem (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) reads at_store = Some loaded /\
 (forall id, List.In id (firrtl.LoCircuit.LoCircuit.read_ids mem) -> Store.acc id final_store = Store.acc id loaded) /\
 (forall id, List.In id at_known -> Store.acc id final_store = Store.acc id at_store).
Proof.
 move=> History. induction History.
 - contradiction.
 - move=> Unique Disjoint mem Member.
   have [UniqueRest [DisjointRest Separate]] :
    List.NoDup (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets rest) /\
    firrtl.LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known rest (newly_known ++ known) /\
    (forall identifier, List.In identifier (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets chosen) ->
      ~ List.In identifier (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets rest)).
   { eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.chosen_preserves_pending_invariant; eassumption. }
   have Order : Permutation todo (chosen::rest).
   { eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.choose_action_permutation. exact H. }
   have SelectedOrRest : List.In (@Smem VarOrder.T mem) (chosen::rest).
   { eapply Permutation_in; eassumption. }
   destruct SelectedOrRest as [Selected|InRest].
   + subst chosen.
     have Ready : firrtl.LoCircuit.LoCircuit.read_ready mem known = true.
     { eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.choose_action_ready in H. exact H. }
     cbn [firrtl.LoFormalCircuit.LoFormalCircuit.settle_action] in H0.
     destruct (firrtl.LoCircuit.LoCircuit.load_reads (reader mem) mem (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) reads store)
       as [loaded|] eqn:Load; last discriminate.
     inversion H0; subst next_store next_types newly_known next_children.
     exists known,store,loaded. split; [exact Ready|]. split; [exact Load|]. split.
     * intros id Target.
       have Outside : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets id) rest.
       { apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. apply Separate. exact Target. }
       exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.history_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
     * intros id Known.
       have Outside : all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets id) rest.
       { apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. intro Remaining.
         apply (DisjointRest id Remaining). apply List.in_or_app. by right. }
       rewrite (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.history_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Outside).
       eapply firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.load_reads_frame; [exact Load|]. apply/allP=> target Target.
       apply/negP=>/eqP Equal. subst target.
       apply (Disjoint id); [|exact Known].
       have TargetsOrder : Permutation (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets todo)
        (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (@Smem VarOrder.T mem) ++ firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets rest).
       { eapply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.choose_action_targets_permutation. exact H. }
       eapply Permutation_in; [apply Permutation_sym; exact TargetsOrder|].
       apply List.in_or_app. left. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Target).
   + exact (IHHistory UniqueRest DisjointRest mem InRest).
Qed.
Print Assumptions history_memory_snapshot.

Theorem history_async_single_reader choices phase path modules memories reads child todo known store
 types children executed final_store final_types final_known final_children mem port :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.settlement_history choices phase path modules memories reads child todo known store types children
 executed final_store final_types final_known final_children ->
 List.NoDup (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets todo) -> firrtl.LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known todo known ->
 List.In (@Smem VarOrder.T mem) todo ->
 reader mem = [::port] -> read_latency mem = 0 ->
 Store.acc (en port) final_store = [::true] ->
 Store.acc (data port) final_store =
 (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) memories) (Store.acc (addr port) final_store).
Proof.
 move=> History Unique Disjoint Member Ports Latency Enabled.
 have [ks [s [loaded [Ready [Load [Outputs Inputs]]]]]] :=
 history_memory_snapshot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History Unique Disjoint mem Member.
 rewrite /firrtl.LoCircuit.LoCircuit.read_ready Latency Ports /= in Ready.
 move/andP:Ready=>[/andP[AddrKnown /andP[EnKnown _]] _].
 have Addr := Inputs (addr port) (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ AddrKnown).
 have En := Inputs (en port) (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ EnKnown).
 have Out : Store.acc (data port) final_store = Store.acc (data port) loaded.
 { apply Outputs. rewrite /firrtl.LoCircuit.LoCircuit.read_ids Ports. by left. }
 rewrite Ports /firrtl.LoCircuit.LoCircuit.load_reads Latency -En Enabled /= in Load.
 destruct (to_nat (Store.acc (addr port) s) < depth mem) eqn:Bound; last discriminate.
 inversion Load; subst loaded. rewrite Out Store.acc_upd_eq; [by rewrite Addr|exact: eqxx].
Qed.
Print Assumptions history_async_single_reader.
End LoSettledMemorySnapshot.
