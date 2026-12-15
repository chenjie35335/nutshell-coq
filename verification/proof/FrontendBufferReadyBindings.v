From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require X0TypeEnvironment X0ConnectionEquations.
Module FrontendBufferReadyBindings.




Definition positions := [::11713;13321;13477;11647].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11713;lo_module_0_stmt_13321;lo_module_0_stmt_13477;lo_module_0_stmt_11647].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::(48391%num,Fuint 1);(48351%num,Fuint 1);(48505%num,Fuint 1);(48507%num,Fuint 1);(46489%num,Fuint 1);(46404%num,Fuint 1)].
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions field_type.
Print Assumptions statement_pending.
Ltac pending := apply statement_pending; cbn [statements List.In];tauto.
Ltac typed := apply field_type; cbn [typed_fields List.In];tauto.
Lemma reference {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) statements ->
 List.In (sink,Fuint width) typed_fields ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typ. apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - exact (statement_pending _ Member).
 - exact (field_type view _ _ Typ).
Qed.
Ltac route := apply reference; cbn [statements typed_fields List.In];tauto.
End FrontendBufferReadyBindings.
