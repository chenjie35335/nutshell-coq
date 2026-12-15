From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates FastLoSegments
 ReferenceAddPathTypeMembers OriginalX0Assertion ActualRegisterLane ActualFlatEdgeView
 ScoreboardAdmissionCone X0ConnectionEquations.
Module ScoreboardAdmissionBindings.





Definition extra : seq (fstmt VarOrder.T) := [::
(@Snode VarOrder.T (46197%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (46198%num))));
(@Snode VarOrder.T (46193%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (46194%num))));
(@Snode VarOrder.T (46007%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num))));
(@Snode VarOrder.T (46181%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46205%num)) (@Eref VarOrder.T (46204%num))));
(@Snode VarOrder.T (46006%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num))));
(@Snode VarOrder.T (46130%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46200%num)) (@Eref VarOrder.T (46199%num))));
(@Sfcnct VarOrder.T (8143%num) (@Eref VarOrder.T (1296%num)));
(@Sfcnct VarOrder.T (8379%num) (@Eref VarOrder.T (46008%num)))].
Definition statements := NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.cone ++ extra.
Definition positions : seq (nat * nat) := [::(127,0);(127,1);(127,2);(127,5);(127,6);(127,7);(127,8);(127,9);(126,127);(127,4);(126,116);(126,121);(126,118);(126,124);(440,30);(129,68)].
Lemma actual_ast : statements = map reference_type_position_statement positions.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun p : nat * nat => (p.2 < size (segment_source_table p.1)) &&
 type_source_has_leaf p.1 segment_source_tree) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_check : all x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition wire_fields : seq (VarOrder.T * fgtyp) := [:: (8143%num,Fuint 1);(8379%num,Fuint 1)].
Lemma initial_types : all (fun f : VarOrder.T * fgtyp =>
 TE.vtyp f.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) == f.2) wire_fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun f : VarOrder.T * fgtyp =>
 all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) wire_fields = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma statement_member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite actual_ast. move=> Member.
 apply List.in_map_iff in Member as [position [Equal Position]]. subst st.
 have Valid := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Position.
 move/andP: Valid => [Bound Has]. unfold reference_type_position_statement.
 rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact (statement_member st Member).
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_check Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Lemma wire_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In (id,Fuint 1) wire_fields -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
Proof.
 move=> Member. apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   exact (eqP (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member)).
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member).
Qed.
Lemma cone_equations {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.cone.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Pending : List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply statement_pending. unfold statements. apply List.in_or_app. left. exact Member. }
 have Tags : all reference_type_is_node NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.cone = true by reflexivity.
 have Tag := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 destruct st; try discriminate Tag. apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). exact Pending.
Qed.
Print Assumptions cone_equations.
End ScoreboardAdmissionBindings.
