From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView MisaInitialConstants MisaInitialNodeValues ParameterizedRFTransitionCone.
Module MisaInitialEdgeValues.






Definition is_node (st : fstmt VarOrder.T) := match st with Snode _ _ => true | _ => false end.
Lemma dut_bounds : all (fun n => n < size lo_module_0_stmts) (iota 18941 14) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_nodes : all is_node NutProof.MisaInitialConstants.MisaInitialConstants.dut_cone = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_bounds : all (fun n => n < size lo_module_0_stmts) (iota 54102 14) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_nodes : all is_node NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma dut_member st : List.In st NutProof.MisaInitialConstants.MisaInitialConstants.dut_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite -NutProof.MisaInitialConstants.MisaInitialConstants.dut_cone_actual. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ dut_bounds Member).
Qed.
Lemma dut_pending st : List.In st NutProof.MisaInitialConstants.MisaInitialConstants.dut_cone -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (dut_member _ Member).
 have Only := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ dut_nodes Member.
 destruct st; simpl in Only; try discriminate; reflexivity.
Qed.
Lemma reference_member st : List.In st NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone -> List.In st lo_module_0_stmts.
Proof.
 rewrite -NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone_actual. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ reference_bounds Member).
Qed.
Lemma reference_pending st : List.In st NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (reference_member _ Member).
 have Only := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ reference_nodes Member.
 destruct st; simpl in Only; try discriminate; reflexivity.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending.
Lemma node_cone_on_edge {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cone :
 all is_node cone = true ->
 (forall st, List.In st cone -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) ->
 List.Forall (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) cone.
Proof.
 move=> Nodes Pending. apply List.Forall_forall. move=> st Member.
 have Only := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Nodes Member.
 have InPending := Pending st Member.
 destruct st; simpl in Only; try discriminate.
 apply NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. exact InPending.
Qed.
Theorem edge_initial_values_equal {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41986%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 Store.acc (10149%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 apply (NutProof.MisaInitialNodeValues.MisaInitialNodeValues.both_initial_values_equal choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (node_cone_on_edge view NutProof.MisaInitialConstants.MisaInitialConstants.dut_cone dut_nodes dut_pending).
 - exact (node_cone_on_edge view NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone reference_nodes reference_pending).
Qed.
Print Assumptions edge_initial_values_equal.
End MisaInitialEdgeValues.
