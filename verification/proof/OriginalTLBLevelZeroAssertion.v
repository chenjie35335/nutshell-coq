From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel TLBLevelZeroHistory Assertion94Types OriginalX0Assertion LoRootInstances.
Module OriginalTLBLevelZeroAssertion.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module P := LoFormalVerification.LoFormalVerification.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem nutcore_assert94 : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_assert_3_94 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 intros choices inputs result Run _.
 have [state [Root [_ Predicate]]] := TLBLevelZeroHistory.TLBLevelZeroHistory.run_invariant choices inputs result Run.
 unfold lo_assert_backend_wbu_checker_assert_3_94.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 94 choices (R.observation_phase inputs)
 lo_assert_94_enable lo_assert_94_predicate (C.final_state result) x0_top_lookup x0_instance_free)).
 rewrite Root. intro Enabled. unfold P.expr_true. split.
 - exact Assertion94Types.Assertion94Types.assert94_canonical_predicate_type.
 - change (Some (Store.acc (8809%num) (C.current_values state)) = Some [::true]).
   rewrite Predicate. reflexivity.
Qed.
Print Assumptions nutcore_assert94.
End OriginalTLBLevelZeroAssertion.
