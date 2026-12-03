From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView ActualRegisterLane DUTAddControlTypes DUTAddOperandDecodeFlow DUTAddOperandDecodeView DUTOperandDecodeOutputTypes.
Module DOV := ActualFlatEdgeView.ActualFlatEdgeView.
Definition dut_operand_decoder_output_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11754;lo_module_0_stmt_11755;lo_module_0_stmt_11758;lo_module_0_stmt_11759].
Definition dut_operand_decoder_output_positions : seq(nat*nat) := [::(91,106);(91,107);(91,110);(91,111)].
Lemma dut_operand_decoder_output_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) dut_operand_decoder_output_positions=dut_operand_decoder_output_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_decoder_output_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) dut_operand_decoder_output_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_operand_decoder_output_member st : List.In st dut_operand_decoder_output_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- dut_operand_decoder_output_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos dut_operand_decoder_output_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma dut_operand_decoder_output_filter : all(fun st=>match st with Sfcnct id _=>~~(id \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)|_=>false end) dut_operand_decoder_output_statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma dut_operand_decoder_output_pending sink body : List.In(@Sfcnct VarOrder.T sink body) dut_operand_decoder_output_statements -> List.In(@Sfcnct VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact(dut_operand_decoder_output_member _ Member).
 exact(TFN.all_list_member _ _ _ _ dut_operand_decoder_output_filter Member).
Qed.
Theorem operand_decode_output_48465 choices phase previous inputs states (view:DOV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_operand_decoder_frontier -> Store.acc identifier (DOV.C.current_values(DOV.view_state view))=word) ->
 Store.acc (48465%num)(DOV.C.current_values(DOV.view_state view))=([::false]).
Proof.
 move=> Values.
 have Decoded := dut_add_operand_decoder_in_view choices phase previous inputs states view Values.
 have Source : Store.acc (49911%num)(DOV.C.current_values(DOV.view_state view))=([::false]).
 { apply (proj2 (Decoded (49911%num) (Fuint 1) ([::false]) (ltac:(cbn[dut_add_operand_decoder_targets List.In];tauto)))). }
 have Connection : Store.acc (48465%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (49911%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply dut_operand_decoder_output_pending. cbn[dut_operand_decoder_output_statements List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (operand_decode_output_types_in_view choices phase previous inputs states view) (48465%num,Fuint 1)). cbn[operand_decode_output_type_frontier List.In];tauto. }
 by rewrite Connection Source.
Qed.
Print Assumptions operand_decode_output_48465.
Theorem operand_decode_output_48464 choices phase previous inputs states (view:DOV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_operand_decoder_frontier -> Store.acc identifier (DOV.C.current_values(DOV.view_state view))=word) ->
 Store.acc (48464%num)(DOV.C.current_values(DOV.view_state view))=([::false]).
Proof.
 move=> Values.
 have Decoded := dut_add_operand_decoder_in_view choices phase previous inputs states view Values.
 have Source : Store.acc (49910%num)(DOV.C.current_values(DOV.view_state view))=([::false]).
 { apply (proj2 (Decoded (49910%num) (Fuint 1) ([::false]) (ltac:(cbn[dut_add_operand_decoder_targets List.In];tauto)))). }
 have Connection : Store.acc (48464%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (49910%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply dut_operand_decoder_output_pending. cbn[dut_operand_decoder_output_statements List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (operand_decode_output_types_in_view choices phase previous inputs states view) (48464%num,Fuint 1)). cbn[operand_decode_output_type_frontier List.In];tauto. }
 by rewrite Connection Source.
Qed.
Print Assumptions operand_decode_output_48464.
Theorem operand_decode_output_48461 choices phase previous inputs states (view:DOV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_operand_decoder_frontier -> Store.acc identifier (DOV.C.current_values(DOV.view_state view))=word) ->
 Store.acc (48461%num)(DOV.C.current_values(DOV.view_state view))=(from_nat 5 2).
Proof.
 move=> Values.
 have Decoded := dut_add_operand_decoder_in_view choices phase previous inputs states view Values.
 have Source : Store.acc (49907%num)(DOV.C.current_values(DOV.view_state view))=(from_nat 5 2).
 { apply (proj2 (Decoded (49907%num) (Fuint 5) (from_nat 5 2) (ltac:(cbn[dut_add_operand_decoder_targets List.In];tauto)))). }
 have Connection : Store.acc (48461%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (49907%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply dut_operand_decoder_output_pending. cbn[dut_operand_decoder_output_statements List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (operand_decode_output_types_in_view choices phase previous inputs states view) (48461%num,Fuint 5)). cbn[operand_decode_output_type_frontier List.In];tauto. }
 by rewrite Connection Source.
Qed.
Print Assumptions operand_decode_output_48461.
Theorem operand_decode_output_48460 choices phase previous inputs states (view:DOV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_operand_decoder_frontier -> Store.acc identifier (DOV.C.current_values(DOV.view_state view))=word) ->
 Store.acc (48460%num)(DOV.C.current_values(DOV.view_state view))=(from_nat 5 3).
Proof.
 move=> Values.
 have Decoded := dut_add_operand_decoder_in_view choices phase previous inputs states view Values.
 have Source : Store.acc (49906%num)(DOV.C.current_values(DOV.view_state view))=(from_nat 5 3).
 { apply (proj2 (Decoded (49906%num) (Fuint 5) (from_nat 5 3) (ltac:(cbn[dut_add_operand_decoder_targets List.In];tauto)))). }
 have Connection : Store.acc (48460%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (49906%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection.
 - apply dut_operand_decoder_output_pending. cbn[dut_operand_decoder_output_statements List.In];tauto.
 - apply (proj1 (List.Forall_forall _ _) (operand_decode_output_types_in_view choices phase previous inputs states view) (48460%num,Fuint 5)). cbn[operand_decode_output_type_frontier List.In];tauto. }
 by rewrite Connection Source.
Qed.
Print Assumptions operand_decode_output_48460.
