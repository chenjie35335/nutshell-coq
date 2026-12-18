From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import RFPortCertificates RFPortRegister TLBExecution.
Strategy -100 [nut_pending nut_initial_known].
Module RFPortWires.
Definition wires : seq (VarOrder.T * nat) := [::
 (8427%num,5);(8499%num,5);(8498%num,5);(8429%num,1);(8425%num,64);(8544%num,1)].
Definition positions := [::94039;93969;93970;94038;94040;93924].
Definition statements := [::lo_module_0_stmt_94039;lo_module_0_stmt_93969;lo_module_0_stmt_93970;
   lo_module_0_stmt_94038;lo_module_0_stmt_94040;lo_module_0_stmt_93924].
Lemma checked : all (fun entry =>
 TE.vtyp entry.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint entry.2) wires.
Proof. vm_compute. reflexivity. Qed.
Lemma framed : all (fun entry => all
 (X0ConnectionEquations.X0ConnectionEquations.type_node_outside entry.1) lo_module_0_stmts) wires.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i => i < size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Definition pending_test (st:LoCircuit.LoCircuit.stmt) :=
 match st with Sfcnct v _ => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) | _ => false end.
Lemma valid : all pending_test statements.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma pending st : List.In st statements -> List.In st nut_pending.
Proof.
 move=> M. unfold nut_pending,LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -locations in M. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);
   last exact M. move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds InList).
 - have Ok := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ valid M.
   destruct st; try discriminate Ok; exact Ok.
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Lemma wire {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id width :
 List.In (id,width) wires ->
 TE.vtyp id (ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 move=> Member. apply (ActualRegisterLane.lane_type_from_frame view).
 - exact (eqP (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ checked Member)).
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ framed Member).
Qed.
End RFPortWires.

Module DUTRFSharedTransitionView.

(* Unified static facts: all register types, a single node-target traversal,
   and the shared destination input.  These are circuit facts, not ISA-state
   correspondence assumptions. *)
Lemma lane_initial_type_certificate :
 all (fun p => TE.vtyp (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)
   (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == Fuint 64) DUTRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_type_frame_certificate :
 all (fun st => all (fun p => NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) st) DUTRFSharedMetadata.lanes)
   lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lane_destination_certificate :
 all (fun p => NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p == (8427%num)) DUTRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp DUTRFSharedMetadata.lanes.

Lemma lane_type_frame p : List.In p DUTRFSharedMetadata.lanes ->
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
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p DUTRFSharedMetadata.lanes -> TE.vtyp (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 move=> Member. apply (ActualRegisterLane.lane_type_from_frame view).
 - 
   have Check := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lane_initial_type_certificate Member.
   exact (eqP Check).
 - exact (lane_type_frame p Member).
Qed.
Lemma lane_destination_id p : List.In p DUTRFSharedMetadata.lanes -> NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p = (8427%num).
Proof.
 move=> Member. have Check := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ lane_destination_certificate Member.
 exact (eqP Check).
Qed.
Lemma lane_destination_type_width p choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p DUTRFSharedMetadata.lanes ->
 TE.vtyp (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) (ActualFlatEdgeView.view_types view) = Fuint 5 /\
 size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) (ActualRegisterLane.lane_store view)) = 5.
Proof.
 move=> Member. rewrite (lane_destination_id p Member). split.
 - exact (RFPortWires.wire view 8427%num 5 ltac:(by left)).
 - rewrite (ActualRegisterLane.lane_reference_connection view 8427%num 8426%num 5
    (RFPortWires.pending lo_module_0_stmt_94039 ltac:(by left))
    (RFPortWires.wire view 8427%num 5 ltac:(by left))).
   by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma lane_cone_equations p choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p DUTRFSharedMetadata.lanes ->
 List.Forall (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view)) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.cone p).
Proof.
 move=> Member. apply List.Forall_forall. move=> st InCone.
 have Tags : all (fun st => match st with Snode _ _ => true | _ => false end) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.cone p) = true by reflexivity.
 have Tag := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags InCone.
 have InModel : List.In st lo_module_0_stmts.
 { apply (DUTRFSharedRegisterView.lane_statement_member p st Member).
   unfold DUTRFSharedASTCertificates.lane_statements. right. apply List.in_or_app. left. exact InCone. }
 destruct st; try discriminate Tag.
 cbn [NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation]. apply (ActualFlatEdgeView.view_nodes view).
 apply snode_is_pending. exact InModel.
Qed.

Definition transition_value p store :=
 if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p) store) then
   if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p) store) then Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) store
   else if Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) store == from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)
        then firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data p) store)
        else Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) store
 else from_nat 64 0.
Theorem lane_next_transition p choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In p DUTRFSharedMetadata.lanes -> size (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (firrtl.LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.view_state view)) =
 transition_value p (ActualRegisterLane.lane_store view).
Proof.
 move=> Member Width.
 have [word [Driver Next]] := DUTRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 have [DestType DestWidth] := lane_destination_type_width p choices phase previous inputs states view Member.
 have [LiteralWidth [Bound Encoding]] := DUTRFSharedMetadata.lane_encoding p Member.
 rewrite Next. unfold transition_value.
 exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.register_transition p choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) word
   (lane_cone_equations p choices phase previous inputs states view Member)
   (lane_register_type p choices phase previous inputs states view Member) Width
   DestType DestWidth LiteralWidth Bound Encoding Driver).
Qed.
Theorem lane_transition_three_views p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 List.In p DUTRFSharedMetadata.lanes ->
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (ActualRegisterLane.lane_store v2) = transition_value p (ActualRegisterLane.lane_store v1).
Proof.
 move=> Member.
 rewrite (DUTRFSharedRegisterView.lane_current_two_views p choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Member).
 apply (lane_next_transition p choices p1 s0 i1 s1 v1 Member).
 exact (DUTRFSharedRegisterView.lane_current_width p choices p0 p1 older i0 s0 i1 s1 v0 v1 Member).
Qed.

End DUTRFSharedTransitionView.

Print Assumptions DUTRFSharedTransitionView.lane_transition_three_views.
