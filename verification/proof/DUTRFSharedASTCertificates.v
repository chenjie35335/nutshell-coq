From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates
 TypeFlowCertificates ReferenceAddPathTypeMembers ParameterizedRFTransitionCone DUTRFSharedMetadata.
Module DUTRFSharedASTCertificates.




Definition lane_positions p : seq nat := [::
 16266 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;
 16402;16403;16404 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;16436 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;16512 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;
 16672 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Definition source_position_valid position :=
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree.
Definition lane_declaration p : firrtl.LoCircuit.LoCircuit.stmt :=
 @Sreg VarOrder.T (@mk_freg VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (Fuint 64) (8145%num)
   (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::false])
     (@Eref VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)))).
Definition lane_statements p :=
 lane_declaration p :: NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.cone p ++
 [:: @Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p)].

(* One table certificate covers all 31 nonzero architectural registers.
   No per-register full-model prefix/suffix or frame scan is generated here. *)
Lemma lane_actual_ast_table :
 List.Forall (fun p => lane_statements p = map source_at (lane_positions p)) NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes.
Proof. unfold NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes, NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lane_indices_and_widths.
 repeat (apply List.Forall_cons; [vm_compute; reflexivity|]). constructor. Qed.
Lemma lane_source_positions_valid :
 all (fun p => all source_position_valid (lane_positions p)) NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma lane_actual_ast p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 lane_statements p = map source_at (lane_positions p).
Proof.
 move=> Member. exact (proj1 (List.Forall_forall _ _) lane_actual_ast_table p Member).
Qed.
Print Assumptions lane_actual_ast_table.
Print Assumptions lane_source_positions_valid.
Print Assumptions lane_actual_ast.
End DUTRFSharedASTCertificates.
