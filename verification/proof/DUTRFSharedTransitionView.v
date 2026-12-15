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









(* Unified static facts: all register types, a single node-target traversal,
   and the shared destination input.  These are circuit facts, not ISA-state
   correspondence assumptions. *)
Lemma lane_initial_type_certificate :
 all (fun p => TE.vtyp (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)
   (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) == Fuint 64) NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_type_frame_certificate :
 all (fun st => all (fun p => NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) st) NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes)
   lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_destination_certificate :
 all (fun p => NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p == (8027%num)) NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes.

Lemma lane_type_frame p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)) lo_module_0_stmts = true.
Proof.
 move=> Member. move: lane_type_frame_certificate.
 generalize lo_module_0_stmts => statements.
 elim: statements => [|st tail IH] //=.
 move/andP=> [Row Tail]. apply/andP. split.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row Member).
 - exact (IH Tail).
Qed.
Lemma lane_register_type p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes -> TE.vtyp (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 move=> Member. apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   have Check := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lane_initial_type_certificate Member.
   exact (eqP Check).
 - exact (lane_type_frame p Member).
Qed.
Lemma lane_destination_id p : List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes -> NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p = (8027%num).
Proof.
 move=> Member. have Check := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lane_destination_certificate Member.
 exact (eqP Check).
Qed.
Lemma lane_destination_type_width p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 TE.vtyp (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 /\
 size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 move=> Member. rewrite (lane_destination_id p Member). split.
 - apply (NutProof.WBUControlFields.WBUControlFields.control_type view).
   cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]. tauto.
 - rewrite (NutProof.WBUControlFields.WBUControlFields.observed_dest view). by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma lane_cone_equations p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 List.Forall (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.cone p).
Proof.
 move=> Member. apply List.Forall_forall. move=> st InCone.
 have Tags : all (fun st => match st with Snode _ _ => true | _ => false end) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.cone p) = true by reflexivity.
 have Tag := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags InCone.
 have InModel : List.In st lo_module_0_stmts.
 { apply (DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_statement_member p st Member).
   unfold NutProof.DUTRFSharedASTCertificates.DUTRFSharedASTCertificates.lane_statements. right. apply List.in_or_app. left. exact InCone. }
 destruct st; try discriminate Tag.
 cbn [NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation]. apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
 apply type_source_snode_pending. exact InModel.
Qed.

Definition transition_value p store :=
 if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p) store) then
   if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p) store) then Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) store
   else if Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) store == from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)
        then firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data p) store)
        else Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) store
 else from_nat 64 0.
Theorem lane_next_transition p choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes -> size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 transition_value p (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Member Width.
 have [word [Driver Next]] := DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 have [DestType DestWidth] := lane_destination_type_width p choices phase previous inputs states view Member.
 have [LiteralWidth [Bound Encoding]] := NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lane_encoding p Member.
 rewrite Next. unfold transition_value.
 exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.register_transition p choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) word
   (lane_cone_equations p choices phase previous inputs states view Member)
   (lane_register_type p choices phase previous inputs states view Member) Width
   DestType DestWidth LiteralWidth Bound Encoding Driver).
Qed.
Theorem lane_transition_three_views p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2) = transition_value p (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1).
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
