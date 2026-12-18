From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
(* Port of the shared DUT RF metadata, AST, position and frame certificates.
   The flattened statement array is indexed directly in the updated model. *)
Module DUTRFSharedMetadata.

(* These are compact candidate bindings.  DUTRFSharedASTCertificates checks
   their instantiated statements against the generated circuit.  x0 is
   deliberately excluded: its physical slot and architectural observation
   have different semantics. *)
Definition lane (index literal_width:nat) : NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.lane_parameters := {|
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register := N.of_nat (81181 - 3*index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_extract := (81298%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_data_alias := (81297%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_select := N.of_nat (81296-index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_gate := N.of_nat (81179-3*index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_zero := N.of_nat (81180-3*index);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset := (8544%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable := (8429%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination := (8427%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data := (8425%num);
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index := index;
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width := literal_width;
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal := from_nat literal_width index
|}.
Definition lane_indices_and_widths : seq (nat*nat) := [::
 (1,1);(2,2);(3,2);(4,3);(5,3);(6,3);(7,3);
 (8,4);(9,4);(10,4);(11,4);(12,4);(13,4);(14,4);(15,4);
 (16,5);(17,5);(18,5);(19,5);(20,5);(21,5);(22,5);(23,5);
 (24,5);(25,5);(26,5);(27,5);(28,5);(29,5);(30,5);(31,5)].
Definition lanes := map (fun iw => lane iw.1 iw.2) lane_indices_and_widths.
Definition encoding_check p :=
 (size (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) == NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p) &&
 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p <= 5) &&
 (zext (5 - NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) == from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)).
Lemma lanes_cover_nonzero_registers : map NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index lanes = iota 1 31.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_registers_unique : uniq (map NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register lanes) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_encodings_checked : all encoding_check lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_encoding p : List.In p lanes ->
 size (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) = NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p /\
 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p <= 5 /\
 zext (5 - NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) = from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p).
Proof.
 move=> Member.
 have Check := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lane_encodings_checked Member.
 move/andP: Check => [/andP [/eqP Width Bound] /eqP Encoding].
 exact (conj Width (conj Bound Encoding)).
Qed.

End DUTRFSharedMetadata.

Module DUTRFSharedPositionCertificates.

Definition declaration_position p := 16519 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p.
Definition drive_position p := 16925 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p.

(* One traversal of the statements, with a shared lane table. Only register
   declarations and connection/invalid targets consult the table. Equality
   of the actual statements at these positions is certified separately. *)
Definition position_check position (st:firrtl.LoCircuit.LoCircuit.stmt) := match st with
 | Sreg reg => all (fun p =>
     if rid reg == NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p then position == declaration_position p else true) DUTRFSharedMetadata.lanes
 | Sfcnct sink _ | Sinvalid sink => all (fun p =>
     if sink == NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p then position == drive_position p else true) DUTRFSharedMetadata.lanes
 | _ => true end.
Fixpoint position_scan offset (ss:seq firrtl.LoCircuit.LoCircuit.stmt) : bool := match ss with
 | [::] => true
 | st::tail => position_check offset st && position_scan offset.+1 tail end.
Lemma all_lane_positions_certificate : position_scan 0 lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_lanes_initial_known_certificate :
 all (fun p => NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p \in nut_initial_known) DUTRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.

End DUTRFSharedPositionCertificates.

Module DUTRFSharedASTCertificates.

Definition lane_positions p : seq nat := [::
 16519 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;
 16655;16656;16657 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;16689 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;16765 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p;
 16925 + NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p].
Definition source_at position := nth (@Sskip VarOrder.T) lo_module_0_stmts position.
Definition source_position_valid position := position < size lo_module_0_stmts.
Definition lane_declaration p : firrtl.LoCircuit.LoCircuit.stmt :=
 @Sreg VarOrder.T (@mk_freg VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (Fuint 64) (8545%num)
   (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::false])
     (@Eref VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)))).
Definition lane_statements p :=
 lane_declaration p :: NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.cone p ++
 [:: @Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p)].

(* One table certificate covers all 31 nonzero architectural registers.
   No per-register full-model prefix/suffix or frame scan is generated here. *)
Lemma lane_actual_ast_table :
 List.Forall (fun p => lane_statements p = map source_at (lane_positions p)) DUTRFSharedMetadata.lanes.
Proof. unfold DUTRFSharedMetadata.lanes, DUTRFSharedMetadata.lane_indices_and_widths.
 repeat (apply List.Forall_cons; [vm_compute; reflexivity|]). constructor. Qed.
Lemma lane_source_positions_valid :
 all (fun p => all source_position_valid (lane_positions p)) DUTRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma lane_actual_ast p : List.In p DUTRFSharedMetadata.lanes ->
 lane_statements p = map source_at (lane_positions p).
Proof.
 move=> Member. exact (proj1 (List.Forall_forall _ _) lane_actual_ast_table p Member).
Qed.

End DUTRFSharedASTCertificates.

Module DUTRFSharedFrameCertificates.
Include DUTRFSharedPositionCertificates.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known nut_pending DUTRFSharedMetadata.lanes.
Lemma position_scan_nth offset ss index :
 position_scan offset ss = true -> Nat.lt index (size ss) ->
 position_check (offset + index) (nth (@Sskip VarOrder.T) ss index) = true.
Proof.
 move: offset index. induction ss as [|head tail IH]; intros offset index Scan Bound.
 - cbn [size] in Bound. lia.
 - cbn [position_scan] in Scan. move/andP: Scan => [Head Tail].
   destruct index as [|index].
   + by rewrite addn0.
   + have TailBound : Nat.lt index (size tail) by cbn [size] in Bound; lia.
     have Fact := IH offset.+1 index Tail TailBound.
     rewrite addSn in Fact. by rewrite addnS.
Qed.
Lemma actual_position_check index : Nat.lt index (size lo_module_0_stmts) ->
 position_check index (nth (@Sskip VarOrder.T) lo_module_0_stmts index) = true.
Proof.
 move=> Bound.
 have Check := position_scan_nth 0 lo_module_0_stmts index all_lane_positions_certificate Bound.
 by rewrite add0n in Check.
Qed.
Lemma declaration_position_unique p position reg :
 List.In p DUTRFSharedMetadata.lanes -> position_check position (@Sreg VarOrder.T reg) = true ->
 rid reg = NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p -> position = declaration_position p.
Proof.
 move=> Member Checked Same.
 have One := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 rewrite Same eqxx /= in One. exact (eqP One).
Qed.
Lemma connection_position_unique p position sink body :
 List.In p DUTRFSharedMetadata.lanes -> position_check position (@Sfcnct VarOrder.T sink body) = true ->
 sink = NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p -> position = drive_position p.
Proof.
 move=> Member Checked Same.
 have One := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 rewrite Same eqxx /= in One. exact (eqP One).
Qed.
Lemma invalid_position_unique p position sink :
 List.In p DUTRFSharedMetadata.lanes -> position_check position (@Sinvalid VarOrder.T sink) = true ->
 sink = NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p -> position = drive_position p.
Proof.
 move=> Member Checked Same.
 have One := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 rewrite Same eqxx /= in One. exact (eqP One).
Qed.

Theorem lane_declaration_frames p : List.In p DUTRFSharedMetadata.lanes ->
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)) (take (declaration_position p) lo_module_0_stmts) = true /\
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)) (drop (declaration_position p).+1 lo_module_0_stmts) = true.
Proof.
 move=> Member. apply (NutProof.IndexedRegisterFrames.IndexedRegisterFrames.outside_except_index_frames firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T)).
 intros index Bound Different.
 have Check := actual_position_check index Bound.
 destruct (nth (@Sskip VarOrder.T) lo_module_0_stmts index) eqn:At;
   rewrite ?At; cbn [NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside]; try reflexivity.
 apply/negP => /eqP Same. apply Different.
 apply (declaration_position_unique p index _ Member Check). symmetry. exact Same.
Qed.
Theorem lane_drive_tail_frame p : List.In p DUTRFSharedMetadata.lanes ->
 all (register_outside (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)) (drop (drive_position p).+1 lo_module_0_stmts) = true.
Proof.
 move=> Member. apply (NutProof.IndexedRegisterFrames.IndexedRegisterFrames.outside_after_index_frame firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T)).
 intros index Bound Later.
 have Check := actual_position_check index Bound.
 destruct (nth (@Sskip VarOrder.T) lo_module_0_stmts index) eqn:At;
   rewrite ?At; cbn [register_outside]; try reflexivity.
 - apply/negP => /eqP Same.
   have Equal := connection_position_unique p index _ _ Member Check (esym Same).
   lia.
 - apply/negP => /eqP Same.
   have Equal := invalid_position_unique p index _ Member Check (esym Same).
   lia.
Qed.
Lemma lane_initial_known p : List.In p DUTRFSharedMetadata.lanes -> NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p \in nut_initial_known.
Proof.
 move=> Member. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ all_lanes_initial_known_certificate Member).
Qed.
Theorem lane_pending_frame p : List.In p DUTRFSharedMetadata.lanes ->
 all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)) nut_pending = true.
Proof.
 move=> Member. apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) Target
   (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (lane_initial_known p Member))).
Qed.

End DUTRFSharedFrameCertificates.
