From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView.
Module ReferenceMRecognitionBindings.
Definition positions := [::29057;29056;29055;29054;29053;29052;29051;29050;29049;29048;29047;29046;29045;29044;29043;29042;29041;29040;29039;29038;29037;29036;29035;29034;29058;29059].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_29057;lo_module_0_stmt_29056;lo_module_0_stmt_29055;lo_module_0_stmt_29054;lo_module_0_stmt_29053;lo_module_0_stmt_29052;lo_module_0_stmt_29051;lo_module_0_stmt_29050;lo_module_0_stmt_29049;lo_module_0_stmt_29048;lo_module_0_stmt_29047;lo_module_0_stmt_29046;lo_module_0_stmt_29045;lo_module_0_stmt_29044;lo_module_0_stmt_29043;lo_module_0_stmt_29042;lo_module_0_stmt_29041;lo_module_0_stmt_29040;lo_module_0_stmt_29039;lo_module_0_stmt_29038;lo_module_0_stmt_29037;lo_module_0_stmt_29036;lo_module_0_stmt_29035;lo_module_0_stmt_29034;lo_module_0_stmt_29058;lo_module_0_stmt_29059].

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
End ReferenceMRecognitionBindings.
