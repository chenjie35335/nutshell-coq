From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone QueuePacketWriteSemantics MemoryQueueAcceptedWrite MemoryQueueWriterBindings.
From NutProof Require ReferenceMemoryAddressTypes ReferenceMemoryStoreDoubleDataFacts.
Module ReferenceMemoryAddressPorts.
Definition positions := [::51348;51345;53994;53991;54351;54348].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_51348;lo_module_0_stmt_51345;lo_module_0_stmt_53994;lo_module_0_stmt_53991;lo_module_0_stmt_54351;lo_module_0_stmt_54348].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq(VarOrder.T*fgtyp):=[::(10053%num,Fuint 64);(10056%num,Fuint 64);(9127%num,Fuint 64);(9139%num,Fuint 64)].
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions field_type.
Print Assumptions statement_pending.





Ltac member := apply statement_pending;cbn [statements List.In];tauto.
Ltac typed := apply field_type;cbn [typed_fields List.In];tauto.
Lemma reference {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) statements ->
 List.In (sink,Fuint width) typed_fields ->
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint width)(Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typ. exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width (statement_pending _ Member) (field_type view _ _ Typ)).
Qed.


Theorem store_port {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 9127%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 15116%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have T:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 15116%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10271%num (@Eref VarOrder.T 15116%num) ltac:(member).
 have Value:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)10271%num 15116%num T Node.
 have Wire:=reference view 10053%num 10271%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have Port:=reference view 9127%num 10053%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 by rewrite Port Wire Value !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem load_port {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 9139%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 15120%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have T:=NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 15120%num ltac:(cbn[NutProof.ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10274%num (@Eref VarOrder.T 15120%num) ltac:(member).
 have Value:=NutProof.ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)10274%num 15120%num T Node.
 have Wire:=reference view 10056%num 10274%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have Port:=reference view 9139%num 10056%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 by rewrite Port Wire Value !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions store_port.
Print Assumptions load_port.
End ReferenceMemoryAddressPorts.
