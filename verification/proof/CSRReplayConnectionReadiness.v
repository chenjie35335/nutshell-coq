From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require NutCoreModel FastKeyCertificates FastLoEvaluation CSRReplayReadyOrder CSRReplayFullKnownCoverage CSRReplayStaticInitial128.
Module CSRReplayConnectionReadiness.
Definition possible_known := CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known ++ LoFormalNodeEquations.LoFormalNodeEquations.pending_targets (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
Definition possible_cache := FastKeyCertificates.key_set (CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known ++ LoFormalNodeEquations.LoFormalNodeEquations.pending_targets (FastLoEvaluation.fast_pending NutCoreModel.lo_module_0_stmts)).
Definition connection_ready st := match st with Sfcnct _ body => FastLoEvaluation.fast_ready body possible_cache | _ => true end.
Lemma actual_connection_readiness : all connection_ready NutCoreModel.lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma targets_included todo known :
 (forall action, List.In action todo -> List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets action) known) ->
 List.incl (LoFormalNodeEquations.LoFormalNodeEquations.pending_targets todo) known.
Proof.
 intro Covered. induction todo as [|head tail IH]; intros id Member; first contradiction.
 change (List.In id (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets head ++ LoFormalNodeEquations.LoFormalNodeEquations.pending_targets tail)) in Member.
 apply List.in_app_or in Member. destruct Member as [Head|Tail].
 - exact (Covered head (or_introl Logic.eq_refl) id Head).
 - apply IH; last exact Tail. intros action Action. apply Covered. right. exact Action.
Qed.
Lemma possible_known_eq : possible_known = CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known ++ LoFormalNodeEquations.LoFormalNodeEquations.pending_targets (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
Proof. reflexivity. Qed.
Lemma possible_cache_agrees : FastLoEvaluation.known_cache_agrees possible_known possible_cache.
Proof. unfold possible_cache. rewrite FastLoEvaluation.fast_pending_correct. unfold possible_known. exact (FastLoEvaluation.build_known_cache_correct _). Qed.
Local Opaque NutCoreModel.lo_module_0_stmts possible_known possible_cache CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known LoCircuit.LoCircuit.pending LoFormalNodeEquations.LoFormalNodeEquations.pending_targets.
Lemma actual_body_ready sink body : List.In (@Sfcnct VarOrder.T sink body) NutCoreModel.lo_module_0_stmts -> LoCircuit.LoCircuit.ready body possible_known = true.
Proof.
 intro Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_connection_readiness Member.
 change (FastLoEvaluation.fast_ready body possible_cache = true) in Check.
 rewrite (FastLoEvaluation.fast_ready_correct body possible_known possible_cache possible_cache_agrees) in Check.
 exact Check.
Qed.
Print Assumptions actual_body_ready.
Lemma known_graph_included known final_known :
 List.incl CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known known ->
 List.incl known final_known ->
 (forall action, List.In action (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets action) final_known) ->
 List.incl possible_known final_known.
Proof.
 intros Seed Known Covered. rewrite possible_known_eq. intros id InPossible. apply List.in_app_or in InPossible.
 destruct InPossible as [Initial|Produced].
 - exact (Known id (Seed id Initial)).
 - exact (targets_included _ _ Covered id Produced).
Qed.
Print Assumptions known_graph_included.
Theorem actual_connections_ready choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children :
 List.incl CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known known ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) known store types children = Some (final_store,final_types,final_known,final_children) ->
 forall sink body, List.In (@Sfcnct VarOrder.T sink body) NutCoreModel.lo_module_0_stmts -> LoCircuit.LoCircuit.ready body final_known = true.
Proof.
 intros Seed Run sink body Member.
 have Coverage:=CSRReplayFullKnownCoverage.CSRReplayFullKnownCoverage.actual_settle_covers choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children Run.
 exact (CSRReplayReadyOrder.CSRReplayReadyOrder.all_known_monotone _ _ _ (known_graph_included known final_known Seed (proj1 Coverage) (proj2 Coverage)) (actual_body_ready sink body Member)).
Qed.
Print Assumptions actual_connection_readiness.
Print Assumptions actual_connections_ready.
End CSRReplayConnectionReadiness.
