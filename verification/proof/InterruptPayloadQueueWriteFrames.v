(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone
 QueuePacketWriteSemantics InterruptPayloadQueueWriteBindings.
From NutProof Require Import InterruptPayloadQueueWritePositions.
Module InterruptPayloadQueueWriteFrames.
Import InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env nut_initial_known nut_pending InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes.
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
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes -> position_check position (@Sreg VarOrder.T reg) = true ->
 rid reg = QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p -> position = declaration_position p.
Proof.
 move=> Member Checked Same.
 have One := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 rewrite Same eqxx /= in One. exact (eqP One).
Qed.
Lemma connection_position_unique p position sink body :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes -> position_check position (@Sfcnct VarOrder.T sink body) = true ->
 sink = QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p -> position = drive_position p.
Proof.
 move=> Member Checked Same.
 have One := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 rewrite Same eqxx /= in One. exact (eqP One).
Qed.
Lemma invalid_position_unique p position sink :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes -> position_check position (@Sinvalid VarOrder.T sink) = true ->
 sink = QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p -> position = drive_position p.
Proof.
 move=> Member Checked Same.
 have One := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 rewrite Same eqxx /= in One. exact (eqP One).
Qed.

Theorem lane_declaration_frames p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p)) (take (declaration_position p) lo_module_0_stmts) = true /\
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p)) (drop (declaration_position p).+1 lo_module_0_stmts) = true.
Proof.
 move=> Member. apply (IndexedRegisterFrames.IndexedRegisterFrames.outside_except_index_frames LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T)).
 intros index Bound Different.
 have Check := actual_position_check index Bound.
 destruct (nth (@Sskip VarOrder.T) lo_module_0_stmts index) eqn:At;
   rewrite ?At; cbn [LoRFRegisterFacts.LoRFRegisterFacts.reg_outside]; try reflexivity.
 apply/negP => /eqP Same. apply Different.
 apply (declaration_position_unique p index _ Member Check). symmetry. exact Same.
Qed.
Theorem lane_drive_tail_frame p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 all (register_outside (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p)) (drop (drive_position p).+1 lo_module_0_stmts) = true.
Proof.
 move=> Member. apply (IndexedRegisterFrames.IndexedRegisterFrames.outside_after_index_frame LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T)).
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
Lemma lane_initial_known p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes -> QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p \in nut_initial_known.
Proof.
 move=> Member. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ all_lanes_initial_known_certificate Member).
Qed.
Theorem lane_pending_frame p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p)) nut_pending = true.
Proof.
 move=> Member. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) Target
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (lane_initial_known p Member))).
Qed.
Print Assumptions all_lane_positions_certificate.
Print Assumptions lane_declaration_frames.
Print Assumptions lane_drive_tail_frame.
Print Assumptions lane_pending_frame.
End InterruptPayloadQueueWriteFrames.
