From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView MisaInitialConstants MisaInitialNodeValues ParameterizedRFTransitionCone.
Module MisaInitialEdgeValues.
Module C := LoCircuit.LoCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module I := MisaInitialConstants.MisaInitialConstants.
Module V := MisaInitialNodeValues.MisaInitialNodeValues.
Module Q := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition is_node (st : fstmt VarOrder.T) := match st with Snode _ _ => true | _ => false end.
Lemma dut_bounds : all (fun n => n < size lo_module_0_stmts) (iota 18941 14) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_nodes : all is_node I.dut_cone = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_bounds : all (fun n => n < size lo_module_0_stmts) (iota 54102 14) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_nodes : all is_node I.reference_cone = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma dut_member st : List.In st I.dut_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite -I.dut_cone_actual. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ dut_bounds Member).
Qed.
Lemma dut_pending st : List.In st I.dut_cone -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (dut_member _ Member).
 have Only := N.all_list_member _ _ _ _ dut_nodes Member.
 destruct st; simpl in Only; try discriminate; reflexivity.
Qed.
Lemma reference_member st : List.In st I.reference_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite -I.reference_cone_actual. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ reference_bounds Member).
Qed.
Lemma reference_pending st : List.In st I.reference_cone -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (reference_member _ Member).
 have Only := N.all_list_member _ _ _ _ reference_nodes Member.
 destruct st; simpl in Only; try discriminate; reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending.
Lemma node_cone_on_edge {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) cone :
 all is_node cone = true ->
 (forall st, List.In st cone -> List.In st (C.pending lo_module_0_stmts)) ->
 List.Forall (Q.node_equation choices phase [::] (A.view_types view)
   (C.current_values (A.view_state view))) cone.
Proof.
 move=> Nodes Pending. apply List.Forall_forall. move=> st Member.
 have Only := N.all_list_member _ _ _ _ Nodes Member.
 have InPending := Pending st Member.
 destruct st; simpl in Only; try discriminate.
 apply A.view_nodes. exact InPending.
Qed.
Theorem edge_initial_values_equal {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (41986%num) (C.current_values (A.view_state view)) =
 Store.acc (10149%num) (C.current_values (A.view_state view)).
Proof.
 apply (V.both_initial_values_equal choices phase [::] (A.view_types view)).
 - exact (node_cone_on_edge view I.dut_cone dut_nodes dut_pending).
 - exact (node_cone_on_edge view I.reference_cone reference_nodes reference_pending).
Qed.
Print Assumptions edge_initial_values_equal.
End MisaInitialEdgeValues.
