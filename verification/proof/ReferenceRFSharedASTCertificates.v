From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates
 ReferenceAddPathTypeMembers ReferenceRFSharedMetadata.
Module ReferenceRFSharedASTCertificates.



Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Definition source_position_valid position :=
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree.
Definition lane_declaration p : firrtl.LoCircuit.LoCircuit.stmt :=
 @Sreg VarOrder.T (@mk_freg VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (Fuint 64) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)
   (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::false])
     (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)))).
Definition lane_driver p : fexpr VarOrder.T :=
 @Emux VarOrder.T (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_reset p))
   (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p)) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p)).
(* The selected=false annotation is not an AST mutation: the circuit contains
   both valid branches. A later semantic lemma must supply valid=false. *)
Definition invalid_path_statements p : seq firrtl.LoCircuit.LoCircuit.stmt := [::
 @Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_alias_node p));
 @Snode VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_alias_node p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_mux_node p));
 @Snode VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_mux_node p)
   (@Emux VarOrder.T (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_signal p))
     (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.active_value_node p)) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node p)));
 @Snode VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.now_input p));
 @Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.now_input p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p))].
Definition lane_statements p : seq firrtl.LoCircuit.LoCircuit.stmt := [::
 lane_declaration p;
 @Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (lane_driver p);
 @Snode VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p) (@Econst VarOrder.T (Fuint 64) (nseq 64 false));
 @Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p))]
 ++ invalid_path_statements p ++ [::
 @Swire VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.now_input p) (Fuint 64);
 @Swire VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p) (Fuint 64);
 @Swire VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p) (Fuint 64)].
Lemma lane_actual_ast_table :
 List.Forall (fun p => lane_statements p = map source_at (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.statement_positions p)) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
Proof.
 unfold NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
 repeat (apply List.Forall_cons; [vm_compute; reflexivity|]). constructor.
Qed.
Lemma lane_source_positions_valid :
 all (fun p => all source_position_valid (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.statement_positions p)) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
Lemma lane_actual_ast p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 lane_statements p = map source_at (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.statement_positions p).
Proof.
 move=> Member. exact (proj1 (List.Forall_forall _ _) lane_actual_ast_table p Member).
Qed.
Lemma lane_statement_member p statement :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes -> List.In statement (lane_statements p) ->
 List.In statement lo_module_0_stmts.
Proof.
 move=> Member Statement. rewrite (lane_actual_ast p Member) in Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst statement.
 have All := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lane_source_positions_valid Member.
 have Valid := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All Position.
 move/andP: Valid => [Bound Has]. unfold source_at.
 rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree
   (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Print Assumptions lane_actual_ast_table.
Print Assumptions lane_source_positions_valid.
Print Assumptions lane_statement_member.
End ReferenceRFSharedASTCertificates.
