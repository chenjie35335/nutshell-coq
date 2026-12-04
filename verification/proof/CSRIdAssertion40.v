From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From firrtl Require Import LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel CSRIdHistory OriginalX0Assertion X0TypeEnvironment LoRootInstances.
Module CSRIdAssertion40.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module P := LoFormalVerification.LoFormalVerification.
Module T := X0TypeEnvironment.X0TypeEnvironment.
Lemma assert40_predicate_abstract_type : T.abstract_node_types (8696%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert40_canonical_predicate_type : TE.vtyp (8696%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8696%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert40_predicate_abstract_type in Fact. exact Fact.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem nutcore_assert40 : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_assert_57_40 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> choices inputs result Run _.
 have [state [Root [_ [_ [_ [_ [_ [_ Predicate]]]]]]]] := CSRIdHistory.CSRIdHistory.mhartid_run_zero choices inputs result Run.
 unfold lo_assert_backend_wbu_checker_assert_57_40.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 40 choices (R.observation_phase inputs)
 lo_assert_40_enable lo_assert_40_predicate (C.final_state result) x0_top_lookup x0_instance_free)).
 rewrite Root. move=> _. unfold P.expr_true. split; first exact assert40_canonical_predicate_type.
 change (Some (Store.acc (8696%num) (C.current_values state)) = Some [::true]).
 by rewrite Predicate.
Qed.
Print Assumptions nutcore_assert40.
End CSRIdAssertion40.
