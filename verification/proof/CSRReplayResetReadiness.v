From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel FastLoEvaluation CSRReplayStaticInitial128 CSRReplayConnectionReadiness CSRReplayFullKnownCoverage CSRReplayReadyOrder.
Module CSRReplayResetReadiness.
Definition reset_ready (st : fstmt VarOrder.T) := match st with Sreg r => match reset r with
 | NRst => true
 | Rst condition body => FastLoEvaluation.fast_ready condition CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache && FastLoEvaluation.fast_ready body CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache
 end | _ => true end.
Lemma actual_reset_readiness : all reset_ready NutCoreModel.lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known LoCircuit.LoCircuit.pending LoFormalNodeEquations.LoFormalNodeEquations.pending_targets CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache.
Lemma reset_possible r condition body : List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> reset r = Rst condition body ->
 LoCircuit.LoCircuit.ready condition CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known = true /\ LoCircuit.LoCircuit.ready body CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known = true.
Proof.
 intros Member Reset.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_reset_readiness Member.
 cbn [reset_ready] in Check. rewrite Reset in Check. move/andP:Check=>[Condition Body].
 rewrite (FastLoEvaluation.fast_ready_correct condition _ _ CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache_agrees) in Condition.
 rewrite (FastLoEvaluation.fast_ready_correct body _ _ CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache_agrees) in Body.
 exact (conj Condition Body).
Qed.
Theorem actual_resets_ready choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children :
 List.incl CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known known ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) known store types children = Some (final_store,final_types,final_known,final_children) ->
 forall r condition body, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> reset r = Rst condition body ->
 LoCircuit.LoCircuit.ready condition final_known = true /\ LoCircuit.LoCircuit.ready body final_known = true.
Proof.
 intros Seed Run r condition body Member Reset.
 have Coverage:=CSRReplayFullKnownCoverage.CSRReplayFullKnownCoverage.actual_settle_covers choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children Run.
 have Included:=CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.known_graph_included known final_known Seed (proj1 Coverage) (proj2 Coverage).
 have [Condition Body]:=reset_possible r condition body Member Reset.
 split.
 - exact (CSRReplayReadyOrder.CSRReplayReadyOrder.all_known_monotone _ _ _ Included Condition).
 - exact (CSRReplayReadyOrder.CSRReplayReadyOrder.all_known_monotone _ _ _ Included Body).
Qed.
Print Assumptions actual_reset_readiness.
Print Assumptions actual_resets_ready.
End CSRReplayResetReadiness.
