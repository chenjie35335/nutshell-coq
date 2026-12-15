From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane
 ReferenceRFSharedMetadata ReferenceRFSharedASTCertificates ReferenceRFSharedFrameCertificates
 IndexedRegisterFrames LoRFRegisterFacts ReferenceAddPathTypeMembers TypeFlowCertificates
 NutCoreSegmentCertificates ParameterizedRFTransitionCone.
Module ReferenceRFSharedRegisterView.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.

(* Segment membership plus the global uniqueness certificate identifies the
   full-list position; no repeated full-model nth computation is needed. *)
Lemma lane_statement_member p statement :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes -> List.In statement (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statements p) ->
 List.In statement lo_module_0_stmts.
Proof. exact (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statement_member p statement). Qed.
Lemma member_has_index (T:Type) (fallback:T) (ss:seq T) item :
 List.In item ss -> exists index, Nat.lt index (size ss) /\ nth fallback ss index = item.
Proof.
 induction ss as [|head tail IH]; first contradiction.
 move=> [Equal|Member].
 - exists 0. split; [cbn [size]; lia|by subst head].
 - have [index [Bound At]] := IH Member.
   exists index.+1. split; [cbn [size]; lia|exact At].
Qed.
Lemma lane_declaration_at p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p) = NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_declaration p.
Proof.
 move=> Member.
 have InModel : List.In (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_declaration p) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member).
   unfold NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statements. apply List.in_or_app. left. by left. }
 have [index [Bound At]] := member_has_index firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.actual_position_check index Bound. rewrite At in Check.
 have Position := NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position_unique p index
   (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) 64 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_driver_at p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.drive_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.drive_position p) =
 @Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p).
Proof.
 move=> Member.
 have InModel : List.In (@Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p)) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member).
   unfold NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statements. apply List.in_or_app. left. right. by left. }
 have [index [Bound At]] := member_has_index firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.actual_position_check index Bound. rewrite At in Check.
 have Position := NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.connection_position_unique p index (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_declaration_split p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 lo_module_0_stmts = take (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) 64 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)) ::
 drop (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 rewrite {1}(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_drive_split p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 lo_module_0_stmts = take (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.drive_position p) lo_module_0_stmts ++
 @Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p) ::
 drop (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.drive_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_driver_at p Member.
 rewrite {1}(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_register_member p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes -> NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 apply (NutProof.IndexedRegisterFrames.IndexedRegisterFrames.declaration_at_reg_ids lo_module_0_stmts
   (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) 64 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)) (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p)).
 - exact (elimT ltP Bound).
 - exact At.
Qed.

Theorem lane_next_driver p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 exists word,
 firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase [::] (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p))
   (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Some word /\
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) word.
Proof.
 move=> Member. have [Before After] := NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) 64 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)
   (take (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   (take (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.drive_position p) lo_module_0_stmts)
   (drop (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.drive_position p).+1 lo_module_0_stmts) (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p)
   (lane_declaration_split p Member) (lane_drive_split p Member)
   (lane_register_member p Member) Before After (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_drive_tail_frame p Member)).
Qed.
Theorem lane_current_two_views p choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 move=> Member. have [_ After] := NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) 64 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)
   (take (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) (lane_declaration_split p Member)
   After (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_pending_frame p Member)).
Qed.
Theorem lane_next_width p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 size (Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = 64.
Proof.
 move=> Member. have [word [_ Next]] := lane_next_driver p choices phase previous inputs states view Member.
 by rewrite Next NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem lane_current_width p choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes -> size (Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) = 64.
Proof.
 move=> Member.
 rewrite (lane_current_two_views p choices p0 p1 older i0 s0 i1 s1 before after Member).
 exact (lane_next_width p choices p0 older i0 s0 before Member).
Qed.
Print Assumptions lane_next_driver.
Print Assumptions lane_current_two_views.
Print Assumptions lane_current_width.
End ReferenceRFSharedRegisterView.
