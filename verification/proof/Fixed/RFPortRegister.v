From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import RFPortCertificates TLBExecution.
Strategy -100 [nut_pending nut_initial_known].
Module DUTRFSharedRegisterView.

Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env DUTRFSharedMetadata.lanes.

(* Statement membership plus the global uniqueness certificate identifies the
   full-list position; no repeated full-model nth computation is needed. *)
Lemma lane_statement_member p statement :
 List.In p DUTRFSharedMetadata.lanes -> List.In statement (DUTRFSharedASTCertificates.lane_statements p) ->
 List.In statement lo_module_0_stmts.
Proof.
 move=> Member Statement. rewrite (DUTRFSharedASTCertificates.lane_actual_ast p Member) in Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst statement.
 have All := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTRFSharedASTCertificates.lane_source_positions_valid Member.
 have Valid := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All Position.
 exact (nth_list_member _ (@Sskip VarOrder.T) lo_module_0_stmts position Valid).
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
Lemma lane_declaration_at p : List.In p DUTRFSharedMetadata.lanes ->
 DUTRFSharedFrameCertificates.declaration_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (DUTRFSharedFrameCertificates.declaration_position p) = DUTRFSharedASTCertificates.lane_declaration p.
Proof.
 move=> Member.
 have InModel : List.In (DUTRFSharedASTCertificates.lane_declaration p) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member). by left. }
 have [index [Bound At]] := member_has_index firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := DUTRFSharedFrameCertificates.actual_position_check index Bound. rewrite At in Check.
 have Position := DUTRFSharedFrameCertificates.declaration_position_unique p index
   (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8545%num)) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_driver_at p : List.In p DUTRFSharedMetadata.lanes ->
 DUTRFSharedFrameCertificates.drive_position p < size lo_module_0_stmts /\
 nth (@Sskip VarOrder.T) lo_module_0_stmts (DUTRFSharedFrameCertificates.drive_position p) =
 @Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p).
Proof.
 move=> Member.
 have InModel : List.In (@Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p)) lo_module_0_stmts.
 { apply (lane_statement_member p _ Member).
   unfold DUTRFSharedASTCertificates.lane_statements. right.
   apply List.in_or_app. right. by left. }
 have [index [Bound At]] := member_has_index firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) lo_module_0_stmts _ InModel.
 have Check := DUTRFSharedFrameCertificates.actual_position_check index Bound. rewrite At in Check.
 have Position := DUTRFSharedFrameCertificates.connection_position_unique p index (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p) Member Check Logic.eq_refl.
 subst index. split; [apply/ltP; exact Bound|exact At].
Qed.
Lemma lane_declaration_split p : List.In p DUTRFSharedMetadata.lanes ->
 lo_module_0_stmts = take (DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts ++
 @Sreg VarOrder.T (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8545%num)) ::
 drop (DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 rewrite {1}(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_drive_split p : List.In p DUTRFSharedMetadata.lanes ->
 lo_module_0_stmts = take (DUTRFSharedFrameCertificates.drive_position p) lo_module_0_stmts ++
 @Sfcnct VarOrder.T (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p) ::
 drop (DUTRFSharedFrameCertificates.drive_position p).+1 lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_driver_at p Member.
 rewrite {1}(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma lane_register_member p : List.In p DUTRFSharedMetadata.lanes -> NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof.
 move=> Member. have [Bound At] := lane_declaration_at p Member.
 apply (NutProof.IndexedRegisterFrames.IndexedRegisterFrames.declaration_at_reg_ids lo_module_0_stmts
   (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8545%num)) (DUTRFSharedFrameCertificates.declaration_position p)).
 - exact (elimT ltP Bound).
 - exact At.
Qed.

Theorem lane_next_driver p choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p DUTRFSharedMetadata.lanes ->
 exists word,
 firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase [::] (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p))
   (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p) (ActualRegisterLane.lane_store view) (ActualFlatEdgeView.view_types view) = Some word /\
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) word.
Proof.
 move=> Member. have [Before After] := DUTRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (ActualRegisterLane.lane_driver_value view (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8545%num)
   (take (DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   (take (DUTRFSharedFrameCertificates.drive_position p) lo_module_0_stmts)
   (drop (DUTRFSharedFrameCertificates.drive_position p).+1 lo_module_0_stmts) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.driver p)
   (lane_declaration_split p Member) (lane_drive_split p Member)
   (lane_register_member p Member) Before After (DUTRFSharedFrameCertificates.lane_drive_tail_frame p Member)).
Qed.
Theorem lane_current_two_views p choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p DUTRFSharedMetadata.lanes ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (ActualRegisterLane.lane_store after) =
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state before)).
Proof.
 move=> Member. have [_ After] := DUTRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (ActualRegisterLane.lane_current_carry after (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8545%num)
   (take (DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   (ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.view_root before) (lane_declaration_split p Member)
   After (DUTRFSharedFrameCertificates.lane_pending_frame p Member)).
Qed.
Theorem lane_next_width p choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p DUTRFSharedMetadata.lanes ->
 size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view))) = 64.
Proof.
 move=> Member. have [word [_ Next]] := lane_next_driver p choices phase previous inputs states view Member.
 by rewrite Next NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem lane_current_width p choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 List.In p DUTRFSharedMetadata.lanes -> size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (ActualRegisterLane.lane_store after)) = 64.
Proof.
 move=> Member.
 rewrite (lane_current_two_views p choices p0 p1 older i0 s0 i1 s1 before after Member).
 exact (lane_next_width p choices p0 older i0 s0 before Member).
Qed.

End DUTRFSharedRegisterView.

Module DUTRFSharedInitialization.

Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env DUTRFSharedMetadata.lanes.

(* This theorem describes the resetting=true evaluator initialization, whose
   inactive-self register policy produces zero. It does not assume an external
   reset input is asserted and does not constrain an arbitrary edge state. *)
Theorem initial_lane_zero p choices inputs states :
 List.In p DUTRFSharedMetadata.lanes ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Member Run.
 have [_ After] := DUTRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
   (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
   (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8545%num)
   (take (DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   nutcore_top_lookup (DUTRFSharedRegisterView.lane_declaration_split p Member) After
   (DUTRFSharedFrameCertificates.lane_pending_frame p Member) Run).
Qed.

(* DUTRFSharedMetadata.lanes covers precisely architectural indices 1..31, as established by
   DUTRFSharedMetadata.lanes_cover_nonzero_registers. Each fact is about the same actual root
   state, not a separate existential state chosen independently per lane. *)
Theorem initial_all_nonzero_rf_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 List.Forall (fun p =>
   Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
   Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false) DUTRFSharedMetadata.lanes.
Proof.
 move=> Run.
 have [state [Root Existing]] := initial_lane_zero
   (DUTRFSharedMetadata.lane 1 1) choices inputs states ltac:(by left) Run.
 exists state. split; first exact Root.
 apply List.Forall_forall. move=> p Member.
 have [lane_state [LaneRoot [Current Next]]] := initial_lane_zero p choices inputs states Member Run.
 rewrite Root in LaneRoot.
 have Equal := Some_inj LaneRoot. subst lane_state.
 exact (conj Current Next).
Qed.

End DUTRFSharedInitialization.
