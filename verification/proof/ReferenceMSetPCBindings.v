From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView.
Module ReferenceMSetPCBindings.
Definition positions := [::45559;45333;39504;39454;39403;39392;39382;39368;32347;32327;32307;32287;32267;32247;32195;32074].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_45559;lo_module_0_stmt_45333;lo_module_0_stmt_39504;lo_module_0_stmt_39454;lo_module_0_stmt_39403;lo_module_0_stmt_39392;lo_module_0_stmt_39382;lo_module_0_stmt_39368;lo_module_0_stmt_32347;lo_module_0_stmt_32327;lo_module_0_stmt_32307;lo_module_0_stmt_32287;lo_module_0_stmt_32267;lo_module_0_stmt_32247;lo_module_0_stmt_32195;lo_module_0_stmt_32074].

Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Theorem actual_node {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id expr:
 List.In (@Snode VarOrder.T id expr) statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) id expr.
Proof.
 move=>Member. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view id expr(statement_pending _ Member)).
Qed.
Print Assumptions actual_node.
End ReferenceMSetPCBindings.
