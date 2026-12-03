From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion OriginalALUAssertion
 DUTAdd64Cone ActualFlatEdgeView DUTQueueOperandNodes.
Module DV := ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts DV.C.pending DV.C.reg_ids.
Theorem queue_operand_view_equations choices phase previous sample states
 (view : DV.edge_view choices phase previous sample states) :
 queue_operand_equations choices phase
 (@DV.view_types choices phase previous sample states view)
 (DV.C.current_values (@DV.view_state choices phase previous sample states view)).
Proof.
 unfold queue_operand_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := queue_operand_node statement Member.
 subst statement.
 change (OX_N.final_node_equation choices phase [::]
   (@DV.view_types choices phase previous sample states view)
   (DV.C.current_values (@DV.view_state choices phase previous sample states view)) sink body).
 apply (@DV.view_nodes choices phase previous sample states view sink body).
 apply snode_is_pending. exact (queue_operand_member _ Member).
Qed.
Print Assumptions queue_operand_view_equations.
