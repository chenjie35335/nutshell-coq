(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone
 QueuePacketWriteSemantics InterruptPayloadQueueWriteBindings.
From NutProof Require Import InterruptPayloadQueueWritePositions InterruptPayloadQueueWriteFrames.
Module InterruptPayloadQueueWriteRegisterView.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes.

(* Segment membership plus the global uniqueness certificate identifies the
   full-list position; no repeated full-model nth computation is needed. *)
Lemma lane_statement_member p statement :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes -> List.In statement (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.lane_statements p) ->
 List.In statement lo_module_0_stmts.
Proof.
 move=> Member Statement. rewrite (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.lane_actual_ast p Member) in Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst statement.
 have All := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.lane_source_positions_valid Member.
 have Valid := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All Position.
 move/andP: Valid => [Bound Has].
 unfold InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.source_at. rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree
   position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma member_has_index (T:Type) (fallback:T) (ss:seq T) item :
 List.In item ss -> exists index, Nat.lt index (size ss) /\ nth fallback ss index = item.
Proof.
 induction ss as [|head tail IH]; first contradiction.
 move=> [Equal|Member].
 - exists 0. split; [cbn [size]; lia|by subst head].
 - have [index [Bound At]] := IH Member.
   exists index.+1. split; [cbn [size]; lia|exact At].
Qed.
Lemma lane_declaration_at p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p) = InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.lane_declaration p.
Proof.
 move=> Member.
 have InModel : List.In (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.lane_declaration p) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member). by left. }
 have [index [Bound At]] := member_has_index LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.actual_position_check index Bound. rewrite At in Check.
 have Position := InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.declaration_position_unique p index
   (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_driver_at p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.drive_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.drive_position p) =
 @Sfcnct VarOrder.T (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p).
Proof.
 move=> Member.
 have InModel : List.In (@Sfcnct VarOrder.T (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p)) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member).
   unfold InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.lane_statements. right.
   by left. }
 have [index [Bound At]] := member_has_index LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.actual_position_check index Bound. rewrite At in Check.
 have Position := InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.connection_position_unique p index (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_declaration_split p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 lo_module_0_stmts = take (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p) lo_module_0_stmts ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)) ::
 drop (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_drive_split p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 lo_module_0_stmts = take (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.drive_position p) lo_module_0_stmts ++
 @Sfcnct VarOrder.T (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p) ::
 drop (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.drive_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_driver_at p Member.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_register_member p : List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes -> QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 apply (IndexedRegisterFrames.IndexedRegisterFrames.declaration_at_reg_ids lo_module_0_stmts
   (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)) (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p)).
 - exact (elimT ltP Bound).
 - exact At.
Qed.

Theorem lane_next_driver p choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 exists word,
 LoFormalExpr.LoFormalExpr.formal_value choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p))
   (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p) (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Some word /\
 Store.acc (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p)) word.
Proof.
 move=> Member. have [Before After] := InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.lane_declaration_frames p Member.
 exact (ActualRegisterLane.ActualRegisterLane.lane_driver_value view (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)
   (take (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p) lo_module_0_stmts)
   (drop (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p).+1 lo_module_0_stmts)
   (take (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.drive_position p) lo_module_0_stmts)
   (drop (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.drive_position p).+1 lo_module_0_stmts) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.driver p)
   (lane_declaration_split p Member) (lane_drive_split p Member)
   (lane_register_member p Member) Before After (InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.lane_drive_tail_frame p Member)).
Qed.
Theorem lane_current_two_views p choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 Store.acc (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (ActualRegisterLane.ActualRegisterLane.lane_store after) =
 Store.acc (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 move=> Member. have [_ After] := InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.lane_declaration_frames p Member.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry after (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p) (60%num)
   (take (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p) lo_module_0_stmts)
   (drop (InterruptPayloadQueueWritePositions.InterruptPayloadQueueWritePositions.declaration_position p).+1 lo_module_0_stmts)
   (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) (lane_declaration_split p Member)
   After (InterruptPayloadQueueWriteFrames.InterruptPayloadQueueWriteFrames.lane_pending_frame p Member)).
Qed.
Theorem lane_next_width p choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 size (Store.acc (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p).
Proof.
 move=> Member. have [word [_ Next]] := lane_next_driver p choices phase previous inputs states view Member.
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem lane_current_width p choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes -> size (Store.acc (QueuePacketWriteSemantics.QueuePacketWriteSemantics.reg p) (ActualRegisterLane.ActualRegisterLane.lane_store after)) = (QueuePacketWriteSemantics.QueuePacketWriteSemantics.width p).
Proof.
 move=> Member.
 rewrite (lane_current_two_views p choices p0 p1 older i0 s0 i1 s1 before after Member).
 exact (lane_next_width p choices p0 older i0 s0 before Member).
Qed.
Print Assumptions lane_next_driver.
Print Assumptions lane_current_two_views.
Print Assumptions lane_current_width.
End InterruptPayloadQueueWriteRegisterView.
