#!/usr/bin/env python3
from pathlib import Path
import json
root=Path(__file__).resolve().parents[1]
rows=json.loads((root/'reports/reference-add-path-type-dependencies.json').read_text())['nodes']
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel FastLoEvaluation NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypes ActualFlatEdgeView.
Module RMC := LoCircuit.LoCircuit.
Module RMV := ActualFlatEdgeView.ActualFlatEdgeView.

Fixpoint type_source_has_leaf index tree : bool := match tree with
 | SCLeaf n => index == n
 | SCJoin left_tree right_tree => type_source_has_leaf index left_tree || type_source_has_leaf index right_tree end.
Lemma type_source_leaf_inclusion table tree : forall index,
 type_source_has_leaf index tree = true -> List.incl (table index) (segment_denote table tree).
Proof.
 induction tree as [leaf|left_tree LeftIH right_tree RightIH]; move=> index Has statement Member.
 - move/eqP: Has => Equal. subst index. exact Member.
 - move/orP: Has => [Has|Has].
   + apply List.in_or_app. left. exact (LeftIH index Has statement Member).
   + apply List.in_or_app. right. exact (RightIH index Has statement Member).
Qed.
Lemma type_source_nth_member {A} (fallback:A) statements index :
 index < size statements -> List.In (nth fallback statements index) statements.
Proof.
 revert index. induction statements as [|head tail IH]; move=> [|index] Bound; try discriminate.
 - left. reflexivity.
 - right. exact (IH index Bound).
Qed.
Definition reference_add_type_positions : seq (nat * nat) := [::POSITIONS].
Definition reference_type_position_statement (position:nat*nat) :=
 nth (@Sskip VarOrder.T) (segment_source_table position.1) position.2.
Lemma reference_add_type_position_certificate :
 map reference_type_position_statement reference_add_type_positions = reference_add_type_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_type_position_valid :
 all (fun position => (position.2 < size (segment_source_table position.1)) &&
 type_source_has_leaf position.1 segment_source_tree) reference_add_type_positions = true.
Proof. vm_compute. reflexivity. Qed.
Definition reference_type_is_node (statement:fstmt VarOrder.T) := match statement with Snode _ _ => true | _ => false end.
Lemma reference_add_type_nodes_tag_certificate : all reference_type_is_node reference_add_type_nodes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_source_snode_pending statements sink body :
 List.In (@Snode VarOrder.T sink body) statements -> List.In (@Snode VarOrder.T sink body) (RMC.pending statements).
Proof. move=> Member. unfold RMC.pending. apply List.filter_In. split; [exact Member|reflexivity]. Qed.
Local Opaque lo_module_0_stmts RMC.pending reference_add_type_nodes reference_add_type_positions.
Theorem reference_add_type_node_member statement :
 List.In statement reference_add_type_nodes -> List.In statement lo_module_0_stmts.
Proof.
 rewrite <- reference_add_type_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst statement.
 have Valid := TFN.all_list_member _ _ _ position reference_add_type_position_valid Position.
 move/andP: Valid => [Bound Has].
 rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Theorem reference_add_type_equations_in_view choices phase previous inputs states
 (view:RMV.edge_view choices phase previous inputs states) :
 List.Forall (fun statement => match statement with
 | Snode sink body => TFN.final_node_equation choices phase [::] (RMV.view_types view)
   (RMC.current_values (RMV.view_state view)) sink body | _ => False end) reference_add_type_nodes.
Proof.
 apply List.Forall_forall. move=> statement Member.
 have Flag := TFN.all_list_member _ _ _ statement reference_add_type_nodes_tag_certificate Member.
 destruct statement; try discriminate.
 apply (RMV.view_nodes view). apply type_source_snode_pending.
 exact (reference_add_type_node_member _ Member).
Qed.
Print Assumptions reference_add_type_node_member.
Print Assumptions reference_add_type_equations_in_view.
'''.replace('POSITIONS',';'.join(f'({r["position"]//128},{r["position"]%128})' for r in rows))
(root/'proof/ReferenceAddPathTypeMembers.v').write_text(s)
