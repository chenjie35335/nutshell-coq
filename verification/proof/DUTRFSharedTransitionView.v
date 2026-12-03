From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates FastLoSegments
 ActualFlatEdgeView ActualRegisterLane X0ConnectionEquations
 DUTRFSharedMetadata DUTRFSharedASTCertificates DUTRFSharedRegisterView
 ParameterizedRFTransitionCone WBUControlFields WBUControlBindings
 ReferenceAddPathTypeMembers IndexedRegisterFrames.
Module DUTRFSharedTransitionView.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M := DUTRFSharedMetadata.DUTRFSharedMetadata.
Module A := DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module W := WBUControlFields.WBUControlFields.

(* Unified static facts: all register types, a single node-target traversal,
   and the shared destination input.  These are circuit facts, not ISA-state
   correspondence assumptions. *)
Lemma lane_initial_type_certificate :
 all (fun p => TE.vtyp (P.rf_register p)
   (C.type_env lo_module_0_ports nut_segment_declarations) == Fuint 64) M.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_type_frame_certificate :
 all (fun st => all (fun p => X.type_node_outside (P.rf_register p) st) M.lanes)
   lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_destination_certificate :
 all (fun p => P.rf_destination p == (8027%num)) M.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp M.lanes.

Lemma lane_type_frame p : List.In p M.lanes ->
 all (X.type_node_outside (P.rf_register p)) lo_module_0_stmts = true.
Proof.
 move=> Member. move: lane_type_frame_certificate.
 generalize lo_module_0_stmts => statements.
 elim: statements => [|st tail IH] //=.
 move/andP=> [Row Tail]. apply/andP. split.
 - exact (P.N.all_list_member _ _ _ _ Row Member).
 - exact (IH Tail).
Qed.
Lemma lane_register_type p choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 List.In p M.lanes -> TE.vtyp (P.rf_register p) (V.view_types view) = Fuint 64.
Proof.
 move=> Member. apply (L.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   have Check := P.N.all_list_member _ _ _ _ lane_initial_type_certificate Member.
   exact (eqP Check).
 - exact (lane_type_frame p Member).
Qed.
Lemma lane_destination_id p : List.In p M.lanes -> P.rf_destination p = (8027%num).
Proof.
 move=> Member. have Check := P.N.all_list_member _ _ _ _ lane_destination_certificate Member.
 exact (eqP Check).
Qed.
Lemma lane_destination_type_width p choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 List.In p M.lanes ->
 TE.vtyp (P.rf_destination p) (V.view_types view) = Fuint 5 /\
 size (Store.acc (P.rf_destination p) (L.lane_store view)) = 5.
Proof.
 move=> Member. rewrite (lane_destination_id p Member). split.
 - apply (W.control_type view).
   cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]. tauto.
 - rewrite (W.observed_dest view). by rewrite P.fit_uint_low size_low.
Qed.
Lemma lane_cone_equations p choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 List.In p M.lanes ->
 List.Forall (P.node_equation choices phase [::] (V.view_types view) (L.lane_store view)) (P.cone p).
Proof.
 move=> Member. apply List.Forall_forall. move=> st InCone.
 have Tags : all (fun st => match st with Snode _ _ => true | _ => false end) (P.cone p) = true by reflexivity.
 have Tag := P.N.all_list_member _ _ _ _ Tags InCone.
 have InModel : List.In st lo_module_0_stmts.
 { apply (DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_statement_member p st Member).
   unfold A.lane_statements. right. apply List.in_or_app. left. exact InCone. }
 destruct st; try discriminate Tag.
 cbn [P.node_equation]. apply (V.view_nodes view).
 apply type_source_snode_pending. exact InModel.
Qed.

Definition transition_value p store :=
 if is_zero (Store.acc (P.rf_reset p) store) then
   if is_zero (Store.acc (P.rf_write_enable p) store) then Store.acc (P.rf_register p) store
   else if Store.acc (P.rf_destination p) store == from_nat 5 (P.rf_index p)
        then C.fit (Fuint 64) (Store.acc (P.rf_write_data p) store)
        else Store.acc (P.rf_register p) store
 else from_nat 64 0.
Theorem lane_next_transition p choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 List.In p M.lanes -> size (Store.acc (P.rf_register p) (L.lane_store view)) = 64 ->
 Store.acc (P.rf_register p) (C.next_registers (V.view_state view)) =
 transition_value p (L.lane_store view).
Proof.
 move=> Member Width.
 have [word [Driver Next]] := DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 have [DestType DestWidth] := lane_destination_type_width p choices phase previous inputs states view Member.
 have [LiteralWidth [Bound Encoding]] := M.lane_encoding p Member.
 rewrite Next. unfold transition_value.
 exact (P.register_transition p choices phase [::] (V.view_types view) (L.lane_store view) word
   (lane_cone_equations p choices phase previous inputs states view Member)
   (lane_register_type p choices phase previous inputs states view Member) Width
   DestType DestWidth LiteralWidth Bound Encoding Driver).
Qed.
Theorem lane_transition_three_views p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 List.In p M.lanes ->
 Store.acc (P.rf_register p) (L.lane_store v2) = transition_value p (L.lane_store v1).
Proof.
 move=> Member.
 rewrite (DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Member).
 apply (lane_next_transition p choices p1 s0 i1 s1 v1 Member).
 exact (DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_width p choices p0 p1 older i0 s0 i1 s1 v0 v1 Member).
Qed.
Print Assumptions lane_register_type.
Print Assumptions lane_cone_equations.
Print Assumptions lane_next_transition.
Print Assumptions lane_transition_three_views.
End DUTRFSharedTransitionView.
