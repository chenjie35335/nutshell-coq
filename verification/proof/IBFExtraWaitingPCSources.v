From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFCarryPCWaitingEmission IBFCarryPCStep IBFHalfwordPCContract FetchQueueFields DUTIBFIdleSelection DUTIBFControlFields ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics ReferenceRFActiveEffectBindings ReferenceAddPathTypeMembers ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFExtraWaitingPCSources.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac field39:=apply NutProof.IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.field_type;cbn[NutProof.IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.fields List.In];tauto.
Lemma compare_state sink tag expected position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)(from_nat 2 tag))(@Eref VarOrder.T 51294%num))->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 expected ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::from_nat 2 tag==from_nat 2 expected].
Proof.
 move=>Row Valid State.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(from_nat 2 tag)(from_nat 2 expected)))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite !size_from_nat /= !zext0 in Value. exact Value.
Qed.
(* State extra uses the CURRENT input's upper bits with the SAVED halfword
   offset. It must not be silently identified with current request PC. *)
Lemma extra_payload:
 TE.vtyp 51430%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 /\
 Store.acc 51430%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 cat(extract 2 0(Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[HighType High]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51433%num 46566%num 38 3
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,124)51433%num(@Eprim_unop VarOrder.T(Uextr 38 3)(@Eref VarOrder.T 46566%num))(erefl _)(erefl true)).
 have[LowType Low]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51432%num 51292%num 2 0
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,125)51432%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 51292%num))(erefl _)(erefl true)).
 exact(ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::] _ _ 51430%num
 (@Eref VarOrder.T 51433%num)(@Eref VarOrder.T 51432%num)36 3
 (extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 2 0(Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (erefl true)(erefl true)HighType LowType High Low(size_extract _ _ _)(size_extract _ _ _)
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,126)51430%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 51433%num)(@Eref VarOrder.T 51432%num))(erefl _)(erefl true))).
Qed.
Lemma unmasked_output:
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Mask.
 have MT:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MT Mask in Guard.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[SinkType[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,5)51426%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)[::0](@Eref VarOrder.T 51334%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51426%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51427%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in Sink. rewrite(NutProof.IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.field_type view 51427%num ltac:(cbn[NutProof.IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.fields List.In];tauto))in Sink. rewrite -Word in Sink.
 by rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(77,6)51299%num 51426%num 39(erefl _)(erefl true)ltac:(field39))Sink NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem extra_pc:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 cat(extract 2 0(Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>State Mask. have[OtherType Other]:=extra_payload.
 have G0:=compare_state 51345%num 0 1(76,101)(erefl _)(erefl true)State.
 have G1:=compare_state 51363%num 1 1(76,123)(erefl _)(erefl true)State.
 have V1:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(77,3)51428%num 51363%num 51430%num 51429%num 39(erefl _)(erefl true)OtherType ltac:(field39)ltac:(by rewrite G1).
 have PCType:=FetchQueueFields.FetchQueueFields.field_type view 46566%num(Fuint 39)ltac:(cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have V0:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,4)51427%num 51345%num 46566%num 51428%num 39 39(erefl _)(erefl true)PCType ltac:(field39)(erefl _)(erefl _)ltac:(by rewrite G0).
 rewrite(unmasked_output Mask)V0 V1 Other !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat !size_extract.
Qed.
Theorem waiting2_pc:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State Mask. have[OtherType Other]:=extra_payload.
 have G0:=compare_state 51345%num 0 2(76,101)(erefl _)(erefl true)State.
 have G1:=compare_state 51363%num 1 2(76,123)(erefl _)(erefl true)State.
 have G2:=compare_state 51378%num 2 2(76,127)(erefl _)(erefl true)State.
 have V2:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(77,2)51429%num 51378%num 51288%num 51431%num 39(erefl _)(erefl true)(NutProof.IBFCarryPCStep.IBFCarryPCStep.old_type view)ltac:(field39)ltac:(by rewrite G2).
 have V1:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,3)51428%num 51363%num 51430%num 51429%num 39 39(erefl _)(erefl true)OtherType ltac:(field39)(erefl _)(erefl _)ltac:(by rewrite G1).
 have PCType:=FetchQueueFields.FetchQueueFields.field_type view 46566%num(Fuint 39)ltac:(cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have V0:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,4)51427%num 51345%num 46566%num 51428%num 39 39(erefl _)(erefl true)PCType ltac:(field39)(erefl _)(erefl _)ltac:(by rewrite G0).
 by rewrite(unmasked_output Mask)V0 V1 V2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Print Assumptions extra_pc.
Print Assumptions waiting2_pc.
End IBFExtraWaitingPCSources.
