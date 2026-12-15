From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreStatic NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone RFWriteCone LoRFRegisterFacts TLBRegisterProjection.

Module ReferenceArchitecturalPCBindings.
Definition positions := [::28745;51749;54246;51655;54059;54642].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_28745;lo_module_0_stmt_51749;lo_module_0_stmt_54246;lo_module_0_stmt_51655;lo_module_0_stmt_54059;lo_module_0_stmt_54642].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq(VarOrder.T*fgtyp):=[::(9699%num,Fuint 64);(9700%num,Fuint 64);(9850%num,Fuint 64)].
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
Local Transparent lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition driver_body : fexpr VarOrder.T := @Emux VarOrder.T(@Eref VarOrder.T 8902%num)(@Eref VarOrder.T 9851%num)(@Eref VarOrder.T 9850%num).
Definition decl_prefix:=take 54176 lo_module_0_stmts.
Definition decl_suffix:=drop 54177 lo_module_0_stmts.
Lemma decl_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 54176=@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register 9699%num 64 8903%num).
Proof. vm_compute. reflexivity. Qed.
Lemma decl_bound:54176<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma decl_split:lo_module_0_stmts=decl_prefix++(@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register 9699%num 64 8903%num))::decl_suffix.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ decl_bound)decl_nth. reflexivity. Qed.
Definition drive_prefix:=take 54561 lo_module_0_stmts.
Definition drive_suffix:=drop 54562 lo_module_0_stmts.
Lemma drive_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 54561=@Sfcnct VarOrder.T 9699%num driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma drive_bound:54561<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma drive_split:lo_module_0_stmts=drive_prefix++(@Sfcnct VarOrder.T 9699%num driver_body)::drive_suffix.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ drive_bound)drive_nth. reflexivity. Qed.
Lemma is_reg:9699%num \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_known:9699%num \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma decl_before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 9699%num)decl_prefix=true.
Proof. vm_compute. reflexivity. Qed.
Lemma decl_after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 9699%num)decl_suffix=true.
Proof. vm_compute. reflexivity. Qed.
Lemma drive_after:all(register_outside 9699%num)drive_suffix=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 9699%num)nut_pending.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known 9699%num Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ initial_known)).
Qed.
Print Assumptions decl_split.
Print Assumptions drive_split.
Print Assumptions field_type.
End ReferenceArchitecturalPCBindings.
