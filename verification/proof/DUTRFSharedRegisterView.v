From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane
 DUTRFSharedMetadata DUTRFSharedASTCertificates DUTRFSharedFrameCertificates
 IndexedRegisterFrames LoRFRegisterFacts ReferenceAddPathTypeMembers TypeFlowCertificates
 NutCoreSegmentCertificates ParameterizedRFTransitionCone.
Module DUTRFSharedRegisterView.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes.

(* Segment membership plus the global uniqueness certificate identifies the
   full-list position; no repeated full-model nth computation is needed. *)
Lemma lane_statement_member p statement :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes -> List.In statement (NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.lane_statements p) ->
 List.In statement lo_module_0_stmts.
Proof.
 move=> Member Statement. rewrite (NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.lane_actual_ast p Member) in Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst statement.
 have All := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.lane_source_positions_valid Member.
 have Valid := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All Position.
 move/andP: Valid => [Bound Has].
 unfold NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.source_at. rewrite <- segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree
   (Nat.div position 128) Has).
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
Lemma lane_declaration_at p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p) = NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.lane_declaration p.
Proof.
 move=> Member.
 have InModel : List.In (NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.lane_declaration p) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member). by left. }
 have [index [Bound At]] := member_has_index firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.actual_position_check index Bound. rewrite At in Check.
 have Position := NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position_unique p index
   (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8145%num)) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_driver_at p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.drive_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.drive_position p) =
 @Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p).
Proof.
 move=> Member.
 have InModel : List.In (@Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p)) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member).
   unfold NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.lane_statements. right.
   apply List.in_or_app. right. by left. }
 have [index [Bound At]] := member_has_index firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.actual_position_check index Bound. rewrite At in Check.
 have Position := NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.connection_position_unique p index (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_declaration_split p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 lo_module_0_stmts = take (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8145%num)) ::
 drop (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 rewrite {1}(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_drive_split p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 lo_module_0_stmts = take (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.drive_position p) lo_module_0_stmts ++
 @Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p) ::
 drop (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.drive_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_driver_at p Member.
 rewrite {1}(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_register_member p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes -> NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 apply (NutProof.IndexedRegisterFrames.IndexedRegisterFrames.declaration_at_reg_ids lo_module_0_stmts
   (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8145%num)) (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p)).
 - exact (elimT ltP Bound).
 - exact At.
Qed.

Theorem lane_next_driver p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 exists word,
 firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase [::] (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p))
   (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Some word /\
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) word.
Proof.
 move=> Member. have [Before After] := NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8145%num)
   (take (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   (take (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.drive_position p) lo_module_0_stmts)
   (drop (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.drive_position p).+1 lo_module_0_stmts) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p)
   (lane_declaration_split p Member) (lane_drive_split p Member)
   (lane_register_member p Member) Before After (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.lane_drive_tail_frame p Member)).
Qed.
Theorem lane_current_two_views p choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 move=> Member. have [_ After] := NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8145%num)
   (take (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) (lane_declaration_split p Member)
   After (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.lane_pending_frame p Member)).
Qed.
Theorem lane_next_width p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = 64.
Proof.
 move=> Member. have [word [_ Next]] := lane_next_driver p choices phase previous inputs states view Member.
 by rewrite Next NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem lane_current_width p choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes -> size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) = 64.
Proof.
 move=> Member.
 rewrite (lane_current_two_views p choices p0 p1 older i0 s0 i1 s1 before after Member).
 exact (lane_next_width p choices p0 older i0 s0 before Member).
Qed.
Print Assumptions lane_next_driver.
Print Assumptions lane_current_two_views.
Print Assumptions lane_current_width.
End DUTRFSharedRegisterView.
