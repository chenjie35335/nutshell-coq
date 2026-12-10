From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates DUTQueueOutputValidControl .
Module DUTQueueOutputValidFirstView.
Definition positions := iota 63561 3.
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : DUTQueueOutputValidControl.DUTQueueOutputValidFirst.nodes=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_are_nodes : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueOutputValidControl.DUTQueueOutputValidFirst.nodes=true.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Lemma member st : List.In st DUTQueueOutputValidControl.DUTQueueOutputValidFirst.nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=OX_N.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma actual_equations choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) DUTQueueOutputValidControl.DUTQueueOutputValidFirst.nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Node:=OX_N.all_list_member _ _ _ _ nodes_are_nodes Member.
 destruct st; try discriminate.
 apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes.
 apply OriginalALUAssertion.snode_is_pending. exact (member _ Member).
Qed.
Print Assumptions actual_equations.
End DUTQueueOutputValidFirstView.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates DUTQueueOutputValidControl .
Module DUTQueueOutputValidSecondView.
Definition positions := iota 63784 2.
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : DUTQueueOutputValidControl.DUTQueueOutputValidSecond.nodes=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_are_nodes : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueOutputValidControl.DUTQueueOutputValidSecond.nodes=true.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Lemma member st : List.In st DUTQueueOutputValidControl.DUTQueueOutputValidSecond.nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=OX_N.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma actual_equations choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) DUTQueueOutputValidControl.DUTQueueOutputValidSecond.nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Node:=OX_N.all_list_member _ _ _ _ nodes_are_nodes Member.
 destruct st; try discriminate.
 apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes.
 apply OriginalALUAssertion.snode_is_pending. exact (member _ Member).
Qed.
Print Assumptions actual_equations.
End DUTQueueOutputValidSecondView.
