From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFWaitingPredictionTypes IBFBranchIndexSequentialTypes IBFCarryPCWaitingEmission DUTIBFControlFields ReferenceImmediateMuxSemantics ReferenceBitwiseImmediateI FetchSequentialPCStep ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFWaitingPredictionValues.








Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.field_type;cbn[IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.targets List.In];tauto.
Ltac pending:=apply IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.node_pending;cbn[IBFBranchIndexSequentialTypes.IBFBranchIndexSequentialTypes.nodes List.In];tauto.
Lemma unmasked_prediction:
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51340%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Mask.
 have MT:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MT Mask in Guard.
 change(Store.acc 51334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Guard.
 have[SinkType[word[Value Sink]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,84)51331%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51340%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51331%num)[::0](@Eref VarOrder.T 51334%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by rewrite /= Guard.
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51331%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51340%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51340%num(ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51331%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51340%num))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51340%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in Sink. rewrite(IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.field_type view 51340%num ltac:(cbn[IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.targets List.In];tauto))in Sink. rewrite -Word in Sink.
 by rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(77,93)51298%num 51331%num 39(erefl _)(erefl true)ltac:(typ))Sink ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem waiting_then_jump_prediction:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51286%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State Mask.
 have G0:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51345%num 0(76,101)(erefl _)(erefl true)State.
 have G1:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51363%num 1(76,123)(erefl _)(erefl true)State.
 have G2:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51378%num 2(76,127)(erefl _)(erefl true)State.
 have G3:=IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.compare_state3 view 51386%num 3(77,0)(erefl _)(erefl true)State.
 have[_ Base]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51383%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,55)51383%num(@Emux VarOrder.T(@Eref VarOrder.T 51386%num)(@Eref VarOrder.T 51286%num)(@Econst VarOrder.T(Fuint 39)(zeros 39)))(erefl _)(erefl true))(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Base. cbn[LoFirrtl.type_of_fexpr]in Base.
 rewrite(IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.field_type view 51286%num ltac:(cbn[IBFWaitingPredictionTypes.IBFWaitingPredictionTypes.targets List.In];tauto)) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref G3 ?maxnn ?Nat.max_id ?subnn ?zext0 in Base.
 change(Store.acc 51383%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51286%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Base.
 have V2:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51371%num 51378%num 51384%num 51383%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V1:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51356%num 51363%num 51372%num 51371%num ltac:(pending)ltac:(typ)ltac:(typ).
 have V0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51340%num 51345%num 51357%num 51356%num ltac:(pending)ltac:(typ)ltac:(typ).
 by rewrite(unmasked_prediction Mask)V0 G0 V1 G1 V2 G2 Base !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem waiting_then_jump_cf:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51288%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51286%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>State Mask. exact(conj(IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.waiting3_first_pc view State Mask)(waiting_then_jump_prediction State Mask)). Qed.
End Actual.
Print Assumptions waiting_then_jump_cf.
End IBFWaitingPredictionValues.
