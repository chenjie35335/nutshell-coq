From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion OriginalALUAssertion
 DUTAdd64Cone ActualFlatEdgeView DUTISUOperandNodes.

Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids.
Theorem dut_isu_operand_view_equations choices phase previous sample states
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 dut_isu_operand_equations choices phase
 (@NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types choices phase previous sample states view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (@NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state choices phase previous sample states view)).
Proof.
 unfold dut_isu_operand_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := dut_isu_operand_node statement Member.
 subst statement.
 change (OX_N.final_node_equation choices phase [::]
   (@NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types choices phase previous sample states view)
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (@NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state choices phase previous sample states view)) sink body).
 apply (@NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes choices phase previous sample states view sink body).
 apply snode_is_pending. exact (dut_isu_operand_member _ Member).
Qed.
Print Assumptions dut_isu_operand_view_equations.
