From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchIFUUserPacket FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep EffectiveWriteIntent ActualRegisterLane ActualFlatEdgeView ParameterizedRFTransitionCone.
Module FetchAcceptedPNPCSuccessor.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=FetchSequentialPCStep.FetchSequentialPCStep.
Module B:=FetchSequentialPCBindings.FetchSequentialPCBindings.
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
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Theorem actual_request_npc:
 npc(Store.acc 192%num(A.lane_store view))=low 39(Store.acc 51576%num(A.lane_store view)).
Proof.
 rewrite/npc -(low_low _ (Logic.eq_refl true:78<=82))(FetchIFUUserPacket.FetchIFUUserPacket.actual_packet view)!FetchIFUUserPacket.FetchIFUUserPacket.extract39.
 exact(packet_npc _ _ _ (size_low _ _)(size_low _ _)).
Qed.
Lemma accepted_updates:
 Store.acc 46593%num(A.lane_store view)=[::true] ->Store.acc 46719%num(A.lane_store view)=[::true] ->
 Store.acc 51626%num(A.lane_store view)=[::true].
Proof.
 move=>Request Ready.
 have Both:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51654%num 46593%num 46719%num true true ltac:(member)ltac:(field)ltac:(field)Request Ready.
 have[_ Control]:=P.node_legacy choices phase[::] _ _ 51626%num _
 (V.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member))(erefl true).
 rewrite value_binary !P.value_ref in Control. cbn[LoFirrtl.type_of_fexpr]in Control.
 have TL:TE.vtyp 46584%num(V.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(V.view_types view)=Fuint 1 by field.
 rewrite TL TR Both in Control. cbn[LoFirrtl.ebinop_op]in Control. rewrite !zext0 in Control.
 change(Store.acc 51626%num(A.lane_store view)=C.fit(Fuint 1)(orB(Store.acc 46584%num(A.lane_store view))[::true]))in Control.
 rewrite Control P.fit_uint_low. case:(Store.acc 46584%num(A.lane_store view))=>[|b tail];first reflexivity.
 by rewrite orB_cons low_cons low0 orbT.
Qed.
(* This is the variable-successor request frontier: prediction, held
   crossline targets, offsets2/6 and live redirects are all kept. *)
Theorem actual_accepted_next:
 Store.acc 46593%num(A.lane_store view)=[::true] ->Store.acc 46719%num(A.lane_store view)=[::true] ->
 Store.acc 51583%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 46594%num(A.lane_store view))then npc(Store.acc 192%num(A.lane_store view))
 else C.fit(Fuint 39)(zext 7(zeros 31++[::true])).
Proof.
 move=>Request Ready. have Update:=accepted_updates Request Ready.
 rewrite(S.actual_next view).
 case Reset:(is_zero(Store.acc 46594%num(A.lane_store view)));last reflexivity.
 rewrite(S.mux39 view 51582%num 51626%num 51576%num 51583%num ltac:(member)ltac:(field)ltac:(field))Update P.fit_idempotent P.fit_uint_low actual_request_npc.
 reflexivity.
Qed.
End Actual.
Theorem actual_accepted_two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 46593%num(A.lane_store before)=[::true] ->Store.acc 46719%num(A.lane_store before)=[::true] ->
 Store.acc 51583%num(A.lane_store after)=
 if is_zero(Store.acc 46594%num(A.lane_store before))then npc(Store.acc 192%num(A.lane_store before))
 else C.fit(Fuint 39)(zext 7(zeros 31++[::true])).
Proof.
 move=>Request Ready.
 have Carry:=A.lane_current_carry after 51583%num 39 46595%num B.pc_decl_prefix B.pc_decl_suffix(V.view_state before)(V.view_root before)B.pc_decl_split B.pc_decl_after B.pc_pending_frame.
 by rewrite Carry(actual_accepted_next before Request Ready).
Qed.
Print Assumptions actual_accepted_two_views.
End FetchAcceptedPNPCSuccessor.
