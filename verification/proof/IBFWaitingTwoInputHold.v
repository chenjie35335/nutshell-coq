From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFWaitingConsumeTypes DUTIBFIdleSelection IBFFragmentControlTypes DUTIBFControlFields ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics EffectiveWriteIntent ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitingTwoInputHold.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply NutProof.IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.field_type;cbn[NutProof.IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.targets List.In];tauto.
Ltac pending:=apply IBFFragmentControlTypes.IBFFragmentControlTypes.control_equation_pending;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.control_equation_statements List.In];tauto.
Lemma compare_state2 sink tag position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)(from_nat 2 tag))(@Eref VarOrder.T 51294%num)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::from_nat 2 tag==from_nat 2 2].
Proof.
 move=>Row Valid State.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(from_nat 2 tag)(from_nat 2 2)))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite !size_from_nat /= !zext0 in Value. exact Value.
Qed.
Lemma waiting_can_in:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51316%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State Mask.
 have G0:=compare_state2 51345%num 0(76,101)(erefl _)(erefl true)State.
 have G1:=compare_state2 51363%num 1(76,123)(erefl _)(erefl true)State.
 have G2:=compare_state2 51378%num 2(76,127)(erefl _)(erefl true)State.
 have G3:=compare_state2 51386%num 3(77,0)(erefl _)(erefl true)State.
 have[_ Base]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::] _ _ 51381%num 51386%num 1[::true][::false](erefl 1)(erefl 1)
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,57)51381%num(@Emux VarOrder.T(@Eref VarOrder.T 51386%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true)).
 rewrite G3 in Base. change(Store.acc 51381%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Base.
 have[_ V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51373%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,61)51373%num(@Emux VarOrder.T(@Eref VarOrder.T 51378%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 51381%num))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in V2.
 rewrite(NutProof.IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.field_type view 51381%num ltac:(cbn[NutProof.IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.targets List.In];tauto)) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref G2 Base ?Nat.max_id ?maxnn ?subnn ?zext0 in V2.
 change(Store.acc 51373%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V2.
 have V1:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,65)51358%num 51363%num 51374%num 51373%num 1 1(erefl _)(erefl true)ltac:(typ)ltac:(typ)(erefl _)(erefl _)ltac:(by rewrite G1).
 have V0:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(77,74)51341%num 51345%num 51359%num 51358%num 1 1(erefl _)(erefl true)ltac:(typ)ltac:(typ)(erefl _)(erefl _)ltac:(by rewrite G0).
 have Ready:Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite V0 V1 V2.
 have MT:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MT Mask in Guard.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[NT[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,83)51318%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))(erefl _)(erefl true).
 have Cond:firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::0](@Eref VarOrder.T 51334%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=firrtl.LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody 51318%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51341%num))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51341%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in Sink. rewrite(NutProof.IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.field_type view 51341%num ltac:(cbn[NutProof.IBFWaitingConsumeTypes.IBFWaitingConsumeTypes.targets List.In];tauto)) -Word Ready in Sink.
 by rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(77,107)51316%num 51318%num 1(erefl _)(erefl true)ltac:(typ))Sink.
Qed.
Lemma band_false sink left right position side:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc(if side then left else right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Row Valid LT RT Zero.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)Logic.eq_refl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT in Value. cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 destruct side;cbn in Zero;rewrite Zero in Value.
 - rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit rest];first reflexivity. by rewrite andB_cons low_cons low0 ?andbF.
 - rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit rest];first reflexivity. by rewrite andB_cons low_cons low0 ?andbF.
Qed.
Lemma bor_false sink left right position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Row Valid LT RT Left Right.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Row Valid)Logic.eq_refl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT Left Right in Value. exact Value.
Qed.
Theorem actual_no_input_ready:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State Input Mask.
 have Can:=waiting_can_in State Mask.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51466%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,77)51466%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51294%num)(@Econst VarOrder.T(Fuint 2)(from_nat 2 0)))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V0. cbn[LoFirrtl.type_of_fexpr]in V0. rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in V0.
 change(Store.acc 51466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V0.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51465%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,78)51465%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 51294%num)(@Econst VarOrder.T(Fuint 2)(from_nat 2 1)))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V1. cbn[LoFirrtl.type_of_fexpr]in V1. rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in V1.
 change(Store.acc 51465%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V1.
 have Types:=IBFFragmentControlTypes.IBFFragmentControlTypes.field_type view.
 have IdleExtra:=bor_false 51464%num 51466%num 51465%num(76,79)Logic.eq_refl Logic.eq_refl ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)V0 V1.
 have Both:=band_false 51462%num 51464%num 51463%num(76,81)true Logic.eq_refl Logic.eq_refl ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)IdleExtra.
 have ValidLoad:=band_false 51461%num 51462%num 46570%num(76,82)true Logic.eq_refl Logic.eq_refl ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)Both.
 have Load:=band_false 51312%num 51461%num 51460%num(76,83)true Logic.eq_refl Logic.eq_refl ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)ltac:(apply Types;cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto)ValidLoad.
 have[_ Empty]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51315%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,105)51315%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46570%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Empty. cbn[LoFirrtl.type_of_fexpr]in Empty.
 rewrite(IBFFragmentControlTypes.IBFFragmentControlTypes.field_type view 46570%num ltac:(cbn[IBFFragmentControlTypes.IBFFragmentControlTypes.targets List.In];tauto))Input in Empty.
 change(Store.acc 51315%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Empty.
 have Fire:=band_false 51314%num 51317%num 51316%num(77,108)false Logic.eq_refl Logic.eq_refl ltac:(typ)ltac:(typ)Can.
 have Front:=bor_false 51313%num 51315%num 51314%num(77,109)Logic.eq_refl Logic.eq_refl ltac:(typ)ltac:(typ)Empty Fire.
 have Last:=bor_false 51302%num 51313%num 51312%num(77,110)Logic.eq_refl Logic.eq_refl ltac:(typ)ltac:(typ)Front Load.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46318%num 46317%num 1 ltac:(pending)ltac:(typ))
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46317%num 51302%num 1 ltac:(pending)ltac:(typ))Last. reflexivity.
Qed.
End Actual.
Print Assumptions actual_no_input_ready.
End IBFWaitingTwoInputHold.
