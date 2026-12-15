From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFWaitingConsumeTypes IBFFragmentControlTypes IBFCarryPCWaitingEmission DUTIBFControlFields ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics EffectiveWriteIntent ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitingThenJumpConsumes.








Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.field_type;cbn[IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.targets List.In];tauto.
Ltac pending:=apply IBFFragmentControlTypes.IBFFragmentControlTypes.control_equation_pending;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.control_equation_statements List.In];tauto.
Lemma waiting_can_in:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>State Mask.
 have G0:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51345%num 0(76,101)(erefl _)(erefl true)State.
 have G1:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51363%num 1(76,123)(erefl _)(erefl true)State.
 have G2:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51378%num 2(76,127)(erefl _)(erefl true)State.
 have G3:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51386%num 3(77,0)(erefl _)(erefl true)State.
 have[_ Base]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::] _ _ 51381%num 51386%num 1[::true][::false](erefl 1)(erefl 1)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,57)51381%num(@Emux VarOrder.T(@Eref VarOrder.T 51386%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true)).
 rewrite G3 in Base. change(Store.acc 51381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Base.
 have[_ V2]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51373%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,61)51373%num(@Emux VarOrder.T(@Eref VarOrder.T 51378%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 51381%num))(erefl _)(erefl true))(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in V2.
 rewrite(IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.field_type view 51381%num ltac:(cbn[IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.targets List.In];tauto)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref G2 Base ?Nat.max_id ?maxnn ?subnn ?zext0 in V2.
 change(Store.acc 51373%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V2.
 have V1:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,65)51358%num 51363%num 51374%num 51373%num 1 1(erefl _)(erefl true)ltac:(typ)ltac:(typ)(erefl _)(erefl _)ltac:(by rewrite G1).
 have V0:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,74)51341%num 51345%num 51359%num 51358%num 1 1(erefl _)(erefl true)ltac:(typ)ltac:(typ)(erefl _)(erefl _)ltac:(by rewrite G0).
 have Ready:Store.acc 51341%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite V0 V1 V2.
 have MT:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MT Mask in Guard.
 change(Store.acc 51334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[NT[word[Value Sink]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,83)51318%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::0](@Eref VarOrder.T 51334%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51341%num(ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51318%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51341%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in Sink. rewrite(IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.field_type view 51341%num ltac:(cbn[IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.targets List.In];tauto)) -Word Ready in Sink.
 by rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(77,107)51316%num 51318%num 1(erefl _)(erefl true)ltac:(typ))Sink.
Qed.
Lemma bor_right_true sink left right position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right))->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Row Valid LT RT Right.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Right in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(orB(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))[::true]))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit tail];first reflexivity.
 by rewrite orB_cons low_cons low0 orbT.
Qed.
Lemma bor_left_true sink left right position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right))->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Row Valid LT RT Left.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Left in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(orB[::true](Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit tail];first reflexivity.
 by rewrite orB_cons low_cons low0 orTb.
Qed.
Theorem waiting_output_fire_consumes:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>State Mask Valid Ready. have Can:=waiting_can_in State Mask.
 have Fire:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51317%num 46490%num 46226%num true true ltac:(pending)ltac:(typ)ltac:(typ)Ready Valid.
 have Consume:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51314%num 51317%num 51316%num true true ltac:(pending)ltac:(typ)ltac:(typ)Fire Can.
 have First:=bor_right_true 51313%num 51315%num 51314%num(77,109)(erefl _)(erefl true)ltac:(typ)ltac:(typ)Consume.
 have Last:=bor_left_true 51302%num 51313%num 51312%num(77,110)(erefl _)(erefl true)ltac:(typ)ltac:(typ)First.
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46318%num 46317%num 1 ltac:(pending)ltac:(typ))
 (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46317%num 51302%num 1 ltac:(pending)ltac:(typ))Last. reflexivity.
Qed.
End Actual.
Print Assumptions waiting_output_fire_consumes.
End IBFWaitingThenJumpConsumes.
