From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ALUPredictionTypes ReferenceImmediateMuxSemantics ReferenceRFActiveEffectBindings ReferenceAddPathTypeMembers ReferenceBitwiseImmediateI EffectiveWriteIntent ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ALUPredictionAgreement.





Definition fields:seq(VarOrder.T*fgtyp):=[::(41621%num,Fuint 1);(45637%num,Fuint 1);(45756%num,Fuint 1);(45575%num,Fuint 1);(45785%num,Fuint 1);(45784%num,Fuint 1);(45783%num,Fuint 1);(45787%num,Fuint 1);(45786%num,Fuint 1);(41782%num,Fuint 39);(41613%num,Fuint 39)].
Lemma field_type{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof. exact(ALUPredictionTypes.ALUPredictionTypes.field_type view id typ). Qed.
Lemma target_not_register:~~(41782%num \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma prediction_not_register:~~(41613%num \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma target_pending:List.In(@Sfcnct VarOrder.T 41782%num(@Eref VarOrder.T 45567%num))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(135,70)Logic.eq_refl).
 - exact target_not_register.
Qed.
Lemma prediction_pending:List.In(@Sfcnct VarOrder.T 41613%num(@Eref VarOrder.T 8006%num))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(171,15)Logic.eq_refl).
 - exact prediction_not_register.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Lemma bit sink body position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink body ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->exists b,Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b].
Proof.
 move=>Row Valid Typ. have[NT[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink body Row Valid.
 apply EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit.
 by rewrite Sink -NT Typ NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma band sink lhs rhs lb rb position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs))->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp lhs(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1->TE.vtyp rhs(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1->
 Store.acc lhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lb]->Store.acc rhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::rb]->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::lb&&rb].
Proof.
 move=>Row Valid LT RT Left Right.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Left Right in Value. destruct lb,rb;exact Value.
Qed.
Lemma target_size:size(Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 39.
Proof.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41782%num 45567%num 39 target_pending ltac:(typ))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma prediction_size:size(Store.acc 41613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 39.
Proof.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41613%num 8006%num 39 prediction_pending ltac:(typ))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma compare_prediction:
 Store.acc 45786%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~(Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 41613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 45786%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,64)45786%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 41782%num)(@Eref VarOrder.T 41613%num))(erefl _)(erefl true))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field_type view 41782%num(Fuint 39)ltac:(cbn[fields List.In];tauto))(field_type view 41613%num(Fuint 39)ltac:(cbn[fields List.In];tauto))in Value.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value.
 by rewrite target_size prediction_size /= !zext0 in Value.
Qed.
(* Actual no-redirect control cannot silently accept a wrong taken/jump target.
   The not-taken branch remains explicit: its brIdx bit is zero instead. *)
Theorem no_redirect_cases:
 Store.acc 41621%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 45637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 45566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (Store.acc 45785%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 45784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) \/
 (Store.acc 45785%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Valid Bru NoRedirect.
 have[w Wrong]:=bit 45575%num(@Emux VarOrder.T(@Eref VarOrder.T 45785%num)(@Eref VarOrder.T 45784%num)(@Eref VarOrder.T 45783%num))(133,66)(erefl _)(erefl true)ltac:(typ).
 have First:=band 45756%num 41621%num 45637%num true true(133,99)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Valid Bru.
 have Last:=band 45566%num 45756%num 45575%num true w(133,100)(erefl _)(erefl true)ltac:(typ)ltac:(typ)First Wrong.
 have NoWrong:Store.acc 45575%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite Last in NoRedirect. destruct w;first discriminate NoRedirect. exact Wrong. }
 have[s Selector]:=bit 45785%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45789%num)(@Eref VarOrder.T 45604%num))(133,60)(erefl _)(erefl true)ltac:(typ).
 destruct s.
 - left. split;first exact Selector.
   have Sel:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(133,66)45575%num 45785%num 45784%num 45783%num 1(erefl _)(erefl true)ltac:(typ)ltac:(typ)ltac:(by rewrite Selector).
   rewrite Sel in NoWrong. have[b Bit]:=bit 45784%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 41581%num))(133,61)(erefl _)(erefl true)ltac:(typ).
   rewrite Bit in NoWrong. destruct b;first discriminate NoWrong. exact Bit.
 - right. split;first exact Selector.
   have Sel:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(133,66)45575%num 45785%num 45784%num 45783%num 1 1(erefl _)(erefl true)ltac:(typ)ltac:(typ)(erefl _)(erefl _)ltac:(by rewrite Selector).
   have[b Bit]:=bit 45787%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 45788%num)(@Econst VarOrder.T(Fuint 1)[::false]))(133,63)(erefl _)(erefl true)ltac:(typ).
   have[_ Or]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 45783%num _
    (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,65)45783%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 45787%num)(@Eref VarOrder.T 45786%num))(erefl _)(erefl true))(erefl true).
   rewrite value_binary in Or. cbn[LoFirrtl.type_of_fexpr]in Or.
   rewrite(field_type view 45787%num(Fuint 1)ltac:(cbn[fields List.In];tauto))(field_type view 45786%num(Fuint 1)ltac:(cbn[fields List.In];tauto)) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Bit compare_prediction in Or.
   rewrite Sel Or in NoWrong.
   case Equal:(Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==Store.acc 41613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in NoWrong.
   + exact(eqP Equal).
   + destruct b;discriminate NoWrong.
Qed.
End Actual.
Print Assumptions no_redirect_cases.
End ALUPredictionAgreement.
