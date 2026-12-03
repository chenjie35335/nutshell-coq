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
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module A := ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.
Module B := ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.
Module I := IndexedRegisterFrames.IndexedRegisterFrames.
Module R := LoRFRegisterFacts.LoRFRegisterFacts.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env M.lanes.

(* Segment membership plus the global uniqueness certificate identifies the
   full-list position; no repeated full-model nth computation is needed. *)
Lemma lane_statement_member p statement :
 List.In p M.lanes -> List.In statement (A.lane_statements p) ->
 List.In statement lo_module_0_stmts.
Proof. exact (A.lane_statement_member p statement). Qed.
Lemma member_has_index (T:Type) (fallback:T) (ss:seq T) item :
 List.In item ss -> exists index, Nat.lt index (size ss) /\ nth fallback ss index = item.
Proof.
 induction ss as [|head tail IH]; first contradiction.
 move=> [Equal|Member].
 - exists 0. split; [cbn [size]; lia|by subst head].
 - have [index [Bound At]] := IH Member.
   exists index.+1. split; [cbn [size]; lia|exact At].
Qed.
Lemma lane_declaration_at p : List.In p M.lanes ->
 B.declaration_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (B.declaration_position p) = A.lane_declaration p.
Proof.
 move=> Member.
 have InModel : List.In (A.lane_declaration p) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member).
   unfold A.lane_statements. apply List.in_or_app. left. by left. }
 have [index [Bound At]] := member_has_index C.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := B.actual_position_check index Bound. rewrite At in Check.
 have Position := B.declaration_position_unique p index
   (R.inactive_self_register (M.current_register p) 64 (M.lane_clock p)) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_driver_at p : List.In p M.lanes ->
 B.drive_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (B.drive_position p) =
 @Sfcnct VarOrder.T (M.current_register p) (A.lane_driver p).
Proof.
 move=> Member.
 have InModel : List.In (@Sfcnct VarOrder.T (M.current_register p) (A.lane_driver p)) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member).
   unfold A.lane_statements. apply List.in_or_app. left. right. by left. }
 have [index [Bound At]] := member_has_index C.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := B.actual_position_check index Bound. rewrite At in Check.
 have Position := B.connection_position_unique p index (M.current_register p) (A.lane_driver p) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_declaration_split p : List.In p M.lanes ->
 lo_module_0_stmts = take (B.declaration_position p) lo_module_0_stmts ++
 @Sreg VarOrder.T (R.inactive_self_register (M.current_register p) 64 (M.lane_clock p)) ::
 drop (B.declaration_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 rewrite {1}(R.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_drive_split p : List.In p M.lanes ->
 lo_module_0_stmts = take (B.drive_position p) lo_module_0_stmts ++
 @Sfcnct VarOrder.T (M.current_register p) (A.lane_driver p) ::
 drop (B.drive_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_driver_at p Member.
 rewrite {1}(R.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_register_member p : List.In p M.lanes -> M.current_register p \in C.reg_ids lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 apply (I.declaration_at_reg_ids lo_module_0_stmts
   (R.inactive_self_register (M.current_register p) 64 (M.lane_clock p)) (B.declaration_position p)).
 - exact (elimT ltP Bound).
 - exact At.
Qed.

Theorem lane_next_driver p choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 List.In p M.lanes ->
 exists word,
 F.formal_value choices phase [::] (F.ConnectionBody (M.current_register p))
   (A.lane_driver p) (L.lane_store view) (V.view_types view) = Some word /\
 Store.acc (M.current_register p) (C.next_registers (V.view_state view)) = C.fit (Fuint 64) word.
Proof.
 move=> Member. have [Before After] := B.lane_declaration_frames p Member.
 exact (L.lane_driver_value view (M.current_register p) 64 (M.lane_clock p)
   (take (B.declaration_position p) lo_module_0_stmts)
   (drop (B.declaration_position p).+1 lo_module_0_stmts)
   (take (B.drive_position p) lo_module_0_stmts)
   (drop (B.drive_position p).+1 lo_module_0_stmts) (A.lane_driver p)
   (lane_declaration_split p Member) (lane_drive_split p Member)
   (lane_register_member p Member) Before After (B.lane_drive_tail_frame p Member)).
Qed.
Theorem lane_current_two_views p choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)
 (after:V.edge_view choices p1 s0 i1 s1) :
 List.In p M.lanes ->
 Store.acc (M.current_register p) (L.lane_store after) =
 Store.acc (M.current_register p) (C.next_registers (V.view_state before)).
Proof.
 move=> Member. have [_ After] := B.lane_declaration_frames p Member.
 exact (L.lane_current_carry after (M.current_register p) 64 (M.lane_clock p)
   (take (B.declaration_position p) lo_module_0_stmts)
   (drop (B.declaration_position p).+1 lo_module_0_stmts)
   (V.view_state before) (V.view_root before) (lane_declaration_split p Member)
   After (B.lane_pending_frame p Member)).
Qed.
Theorem lane_next_width p choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 List.In p M.lanes ->
 size (Store.acc (M.current_register p) (C.next_registers (V.view_state view))) = 64.
Proof.
 move=> Member. have [word [_ Next]] := lane_next_driver p choices phase previous inputs states view Member.
 by rewrite Next P.fit_uint_low size_low.
Qed.
Theorem lane_current_width p choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)
 (after:V.edge_view choices p1 s0 i1 s1) :
 List.In p M.lanes -> size (Store.acc (M.current_register p) (L.lane_store after)) = 64.
Proof.
 move=> Member.
 rewrite (lane_current_two_views p choices p0 p1 older i0 s0 i1 s1 before after Member).
 exact (lane_next_width p choices p0 older i0 s0 before Member).
Qed.
Print Assumptions lane_next_driver.
Print Assumptions lane_current_two_views.
Print Assumptions lane_current_width.
End ReferenceRFSharedRegisterView.
