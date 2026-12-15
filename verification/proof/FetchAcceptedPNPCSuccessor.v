From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchIFUUserPacket FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep EffectiveWriteIntent ActualRegisterLane ActualFlatEdgeView ParameterizedRFTransitionCone.
Module FetchAcceptedPNPCSuccessor.






Definition npc(word:bits):bits:=high 39(low 78 word).
Lemma packet_npc pc predicted index:size pc= 39 ->size predicted= 39 ->
 high 39(low 78(cat pc(cat predicted index)))=predicted.
Proof.
 move=>PC NPC.
 change(high 39(low 78(pc++(predicted++index)))=predicted).
 rewrite catA.
 have Width:size(pc++predicted)= 78 by rewrite size_cat PC NPC.
 by rewrite(@low_size_cat 78 _ _ Width)(@high_size_cat 39 _ _ NPC).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto.
Ltac field:=apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto.
Theorem actual_request_npc:
 npc(Store.acc 192%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 39(Store.acc 51576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite/npc -(low_low _ (Logic.eq_refl true:78<=82))(FetchIFUUserPacket.FetchIFUUserPacket.actual_packet view)!FetchIFUUserPacket.FetchIFUUserPacket.extract39.
 exact(packet_npc _ _ _ (size_low _ _)(size_low _ _)).
Qed.
Lemma accepted_updates:
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Request Ready.
 have Both:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51654%num 46593%num 46719%num true true ltac:(member)ltac:(field)ltac:(field)Request Ready.
 have[_ Control]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51626%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Control. cbn[LoFirrtl.type_of_fexpr]in Control.
 have TL:TE.vtyp 46584%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite TL TR Both in Control. cbn[LoFirrtl.ebinop_op]in Control. rewrite !zext0 in Control.
 change(Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(orB(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))[::true]))in Control.
 rewrite Control NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. case:(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=>[|b tail];first reflexivity.
 by rewrite orB_cons low_cons low0 orbT.
Qed.
(* This is the variable-successor request frontier: prediction, held
   crossline targets, offsets2/6 and live redirects are all kept. *)
Theorem actual_accepted_next:
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 51583%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then npc(Store.acc 192%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(zext 7(zeros 31++[::true])).
Proof.
 move=>Request Ready. have Update:=accepted_updates Request Ready.
 rewrite(NutProof.FetchSequentialPCStep.FetchSequentialPCStep.actual_next view).
 case Reset:(is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite(NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51582%num 51626%num 51576%num 51583%num ltac:(member)ltac:(field)ltac:(field))Update NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low actual_request_npc.
 reflexivity.
Qed.
End Actual.
Theorem actual_accepted_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 if is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then npc(Store.acc 192%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))
 else firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(zext 7(zeros 31++[::true])).
Proof.
 move=>Request Ready.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51583%num 39 46595%num NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_prefix NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_split NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_decl_after NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.pc_pending_frame.
 by rewrite Carry(actual_accepted_next before Request Ready).
Qed.
Print Assumptions actual_accepted_two_views.
End FetchAcceptedPNPCSuccessor.
