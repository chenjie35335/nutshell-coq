From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView.
Module ReferenceMExceptionBindings.
Definition positions := [::44139;44134;44129;44125;44120;44115;44111;44109;42501;42103;41720;41389;39354;38922;38440;38109;37758;37407;36979;35417;35409;35402;35082;34744;34427;33985;33624;33194;32764;32350;32330;32310;32290;32270;32250;32230;32109;30148;30159;22944;22945;22946].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_44139;lo_module_0_stmt_44134;lo_module_0_stmt_44129;lo_module_0_stmt_44125;lo_module_0_stmt_44120;lo_module_0_stmt_44115;lo_module_0_stmt_44111;lo_module_0_stmt_44109;lo_module_0_stmt_42501;lo_module_0_stmt_42103;lo_module_0_stmt_41720;lo_module_0_stmt_41389;lo_module_0_stmt_39354;lo_module_0_stmt_38922;lo_module_0_stmt_38440;lo_module_0_stmt_38109;lo_module_0_stmt_37758;lo_module_0_stmt_37407;lo_module_0_stmt_36979;lo_module_0_stmt_35417;lo_module_0_stmt_35409;lo_module_0_stmt_35402;lo_module_0_stmt_35082;lo_module_0_stmt_34744;lo_module_0_stmt_34427;lo_module_0_stmt_33985;lo_module_0_stmt_33624;lo_module_0_stmt_33194;lo_module_0_stmt_32764;lo_module_0_stmt_32350;lo_module_0_stmt_32330;lo_module_0_stmt_32310;lo_module_0_stmt_32290;lo_module_0_stmt_32270;lo_module_0_stmt_32250;lo_module_0_stmt_32230;lo_module_0_stmt_32109;lo_module_0_stmt_30148;lo_module_0_stmt_30159;lo_module_0_stmt_22944;lo_module_0_stmt_22945;lo_module_0_stmt_22946].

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
End ReferenceMExceptionBindings.
