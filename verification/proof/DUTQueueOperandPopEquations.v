From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTQueueOperandNodes DUTQueueOperandView DUTQueueOperandSlot0Flow ActualFlatEdgeView.
Module QE := ActualFlatEdgeView.ActualFlatEdgeView.
Lemma queue_operand_pop_node_member st : List.In st queue_operand_slot0_pop_nodes -> List.In st queue_operand_statements.
Proof.
 cbn[queue_operand_slot0_pop_nodes List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst st;
 cbn[queue_operand_statements List.In];tauto.
Qed.
Theorem queue_operand_pop_equations_in_view choices phase previous inputs states
 (view:QE.edge_view choices phase previous inputs states) :
 List.Forall (QVF.actual_node_equation choices phase [::] (QE.view_types view)
 (QE.C.current_values (QE.view_state view))) queue_operand_slot0_pop_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 exact (proj1 (List.Forall_forall _ _) (queue_operand_view_equations choices phase previous inputs states view) st (queue_operand_pop_node_member st Member)).
Qed.
Print Assumptions queue_operand_pop_equations_in_view.
