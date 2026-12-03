From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView ActualRegisterLane DUTAddControlTypes DUTAddDecoderFlow DUTAddControlView.
Module DOV := ActualFlatEdgeView.ActualFlatEdgeView.
Definition dut_decoder_output_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11757;lo_module_0_stmt_11756;lo_module_0_stmt_11761;lo_module_0_stmt_11760].
Definition dut_decoder_output_positions : seq(nat*nat) := [::(91,109);(91,108);(91,113);(91,112)].
Lemma dut_decoder_output_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) dut_decoder_output_positions=dut_decoder_output_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_decoder_output_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) dut_decoder_output_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_decoder_output_member st : List.In st dut_decoder_output_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- dut_decoder_output_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos dut_decoder_output_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma dut_decoder_output_filter : all(fun st=>match st with Sfcnct id _=>~~(id \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)|_=>false end) dut_decoder_output_statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma dut_decoder_output_pending sink body : List.In(@Sfcnct VarOrder.T sink body) dut_decoder_output_statements -> List.In(@Sfcnct VarOrder.T sink body)(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact(dut_decoder_output_member _ Member).
 exact(TFN.all_list_member _ _ _ _ dut_decoder_output_filter Member).
Qed.
Ltac doutput_member := cbn[dut_decoder_output_statements List.In];tauto.
Ltac doutput_type := eapply dut_control_view_type; cbn[dut_add_control_type_frontier List.In];tauto.
Theorem dut_add_decoder_outputs_in_view choices phase previous inputs states (view:DOV.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In(identifier,(typ,word)) dut_add_decoder_frontier -> Store.acc identifier (DOV.C.current_values(DOV.view_state view))=word) ->
 Store.acc (48462%num)(DOV.C.current_values(DOV.view_state view))=from_nat 7 64 /\
 Store.acc (48463%num)(DOV.C.current_values(DOV.view_state view))=from_nat 3 0 /\
 Store.acc (48458%num)(DOV.C.current_values(DOV.view_state view))=from_nat 5 1 /\
 Store.acc (48459%num)(DOV.C.current_values(DOV.view_state view))=[::true].
Proof.
 move=> Values.
 have Decoded:=dut_add_decoder_in_view choices phase previous inputs states view Values.
 have Op:=proj2(Decoded (49908%num)(Fuint 7)(from_nat 7 64) (or_introl Logic.eq_refl)).
 have Fu:=proj2(Decoded (49909%num)(Fuint 3)(from_nat 3 0) (or_intror(or_introl Logic.eq_refl))).
 have Dest:=proj2(Decoded (49904%num)(Fuint 5)(from_nat 5 1) (or_intror(or_intror(or_introl Logic.eq_refl)))).
 have Wen:=proj2(Decoded (49905%num)(Fuint 1)[::true] (or_intror(or_intror(or_intror(or_introl Logic.eq_refl))))).
 have OpConnection : Store.acc (48462%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 {apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection;[apply dut_decoder_output_pending;doutput_member|doutput_type]. }
 have FuConnection : Store.acc (48463%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (49909%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 {apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection;[apply dut_decoder_output_pending;doutput_member|doutput_type]. }
 have DestConnection : Store.acc (48458%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (49904%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 {apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection;[apply dut_decoder_output_pending;doutput_member|doutput_type]. }
 have WenConnection : Store.acc (48459%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (49905%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 {apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection;[apply dut_decoder_output_pending;doutput_member|doutput_type]. }
 split;first by rewrite OpConnection Op.
 split;first by rewrite FuConnection Fu.
 split;[by rewrite DestConnection Dest|by rewrite WenConnection Wen].
Qed.
Print Assumptions dut_add_decoder_outputs_in_view.
