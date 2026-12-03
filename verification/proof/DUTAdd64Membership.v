From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion.

Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
Lemma add64_positions_bounded :
 all (fun i => i < size lo_module_0_stmts) dut_add64_cone_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_member_actual statement :
 List.In statement dut_add64_cone_stmts -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- dut_add64_cone_is_actual_ast_slice.
 apply selected_nth_member. intros i Member.
 exact (@LoFormalNodeEquations.LoFormalNodeEquations.all_list_member nat (fun i => i < size lo_module_0_stmts) dut_add64_cone_positions i add64_positions_bounded Member).
Qed.
Print Assumptions add64_member_actual.
