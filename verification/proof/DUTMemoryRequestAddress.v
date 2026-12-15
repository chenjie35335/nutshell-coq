From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone QueuePacketWriteSemantics MemoryQueueAcceptedWrite MemoryQueueWriterBindings.
From NutProof Require DUTLSUIdleInputsTypes DUTMemoryRequestRouting.
Module DUTMemoryRequestAddress.
Definition positions := [::56527;21629;21944;56529;21945;17885;17886;17879;18031;18100;17538].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_56527;lo_module_0_stmt_21629;lo_module_0_stmt_21944;lo_module_0_stmt_56529;lo_module_0_stmt_21945;lo_module_0_stmt_17885;lo_module_0_stmt_17886;lo_module_0_stmt_17879;lo_module_0_stmt_18031;lo_module_0_stmt_18100;lo_module_0_stmt_17538].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(7574%num,Fuint 64);(7570%num,Fuint 64);(44938%num,Fuint 3);(7956%num,Fuint 64);(7954%num,Fuint 64);(41571%num,Fuint 64);(41570%num,Fuint 64);(44957%num,Fuint 64)].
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
Lemma unary_ref op source store te :
 firrtl.LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op(@Eref VarOrder.T source))store te=
 LoFirrtl.eunop_op op(TE.vtyp source te)(Store.acc source store).
Proof. reflexivity. Qed.
Lemma extract_low64 word:extract 63 0 word=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. symmetry. exact(low_as_extract word(erefl true:0<64)). Qed.
Lemma extract_low39 word:extract 38 0 word=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)word.
Proof. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. symmetry. exact(low_as_extract word(erefl true:0<39)). Qed.
Lemma tail65 word:low(size(firrtl.LoCircuit.LoCircuit.fit(Fuint 65)word)-1)(firrtl.LoCircuit.LoCircuit.fit(Fuint 65)word)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. exact(low_low word (erefl true:64<=65)). Qed.
Lemma fit39_over64 word:firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)word.
Proof. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(low_low word(erefl true:39<=64)). Qed.
Theorem idle_request_address {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44938%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 103%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(LoFirrtl.addB_ext(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7574%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof. move=>Idle.
 have T7574:TE.vtyp 7574%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7570:TE.vtyp 7570%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T44938:TE.vtyp 44938%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typed.
 have T7956:TE.vtyp 7956%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7954:TE.vtyp 7954%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T41571:TE.vtyp 41571%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T41570:TE.vtyp 41570%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T44957:TE.vtyp 44957%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T45025:TE.vtyp 45025%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.node_type_64;cbn[DUTLSUIdleInputsTypes.DUTLSUIdleInputsTypes.targets_64 List.In];tauto.
 have E7956:=reference view 7956%num 7574%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T41415 E41415]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 41415%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41415%num (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (7956%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T41415.
 rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 in T41415. cbn in T41415.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41415.
 cbn[LoFirrtl.type_of_fexpr]in E41415. rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 in E41415.
 have E41571:=reference view 41571%num 41415%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E7954:=reference view 7954%num 7570%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E41570:=reference view 41570%num 7954%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T45150 E45150]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 45150%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45150%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (41571%num)) (@Eref VarOrder.T (41570%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T45150.
 rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 in T45150. cbn in T45150.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45150.
 cbn[LoFirrtl.type_of_fexpr]in E45150. rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 in E45150.
 have [T45026 E45026]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 45026%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45026%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (45150%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T45026.
 rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 in T45026. cbn in T45026.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45026.
 cbn[LoFirrtl.type_of_fexpr]in E45026. rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 in E45026.
 have [T44911 E44911]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 44911%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T44911.
 rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 ?T45026 in T44911. cbn in T44911.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E44911.
 cbn[LoFirrtl.type_of_fexpr]in E44911. rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 ?T45026 in E44911.
 rewrite Idle in E44911. change(Store.acc 44911%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E44911.
 have [T44956 E44956]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 44956%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44956%num (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45026%num)) (@Eref VarOrder.T (45025%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T44956.
 rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 ?T45026 ?T44911 in T44956. cbn in T44956.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E44956.
 cbn[LoFirrtl.type_of_fexpr]in E44956. rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 ?T45026 ?T44911 in E44956.
 have E44957:=reference view 44957%num 44956%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T45254 E45254]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 45254%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45254%num (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T (44957%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T45254.
 rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 ?T45026 ?T44911 ?T44956 in T45254. cbn in T45254.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45254.
 cbn[LoFirrtl.type_of_fexpr]in E45254. rewrite ?T7574 ?T7570 ?T44938 ?T7956 ?T7954 ?T41571 ?T41570 ?T44957 ?T45025 ?T41415 ?T45150 ?T45026 ?T44911 ?T44956 in E45254.
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_103_source view).
 rewrite ?E45254 ?E44957 ?E44956 ?E44911 ?E45026 ?E45150 ?E41570 ?E7954 ?E41571 ?E41415 ?E7956.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext low extract LoFirrtl.addB_ext].
 rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ?extract_low64 ?extract_low39 ?tail65 ?fit39_over64 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions idle_request_address.
End DUTMemoryRequestAddress.
