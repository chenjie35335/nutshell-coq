From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require JALRTargetSelectionBindings ReferenceImmediateMuxSemantics FetchSequentialPCStep ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane SLLWArithmeticFacts.
Module DUTBranchResolvedTarget.






Definition function_code n:=nth 16[::16;17;20;21;22;23]n.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=apply NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.pending;cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.statements List.In];tauto.
Ltac field:=apply NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.field_type;cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.fields List.In];tauto.
Ltac frontier:=apply NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier_type;cbn[NutProof.JALRTargetSelectionBindings.JALRTargetSelectionBindings.frontier List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma pc_plus_offset:
 Store.acc 45792%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have PCType:TE.vtyp 41614%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by frontier.
 have ImmType:TE.vtyp 41576%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by frontier.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,55)45793%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite PCType ImmType in TA,Add. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Add.
 change(TE.vtyp 45793%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65)in TA.
 change(Store.acc 45793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 65)(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Add.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,56)45792%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Width:size(Store.acc 45793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 45792%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 45793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 45793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 by rewrite Tail Width Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 64))(low_low _ (erefl true:64<=65)).
Qed.
Theorem branch_target n:n<6 ->
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(function_code n) ->
 Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 45758%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 39(LoFirrtl.addB_ext(Store.acc 41614%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 else low 39(Store.acc 45757%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Function.
 have N0:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45808%num(@Eprim_unop VarOrder.T(Uextr 3 3)(@Eref VarOrder.T 41617%num))ltac:(member).
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N0 Logic.eq_refl.
 change(TE.vtyp 45808%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T0.
 change(Store.acc 45808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 3 3(Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V0.
 have Bit:extract 3 3(from_nat 7(function_code n))=[::false].
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 rewrite Function Bit in V0. change(Store.acc 45808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V0.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,41)45604%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in V1. cbn[LoFirrtl.type_of_fexpr]in V1. rewrite T0 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V0 in V1.
 change(Store.acc 45604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V1.
 have[_ V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,57)45790%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V2. cbn[LoFirrtl.type_of_fexpr]in V2.
 have TL:TE.vtyp 45792%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by field.
 have TR:TE.vtyp 45791%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65 by field.
 rewrite TL TR !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 in V2.
 change(Store.acc 45790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 65)(zext 1(Store.acc 45792%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 have[_ V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,58)45574%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 change(Store.acc 45574%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(extract 38 0(Store.acc 45790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 have Select:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 45567%num 45758%num 45757%num 45574%num ltac:(member)ltac:(field)ltac:(field).
 have Output:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41782%num 45567%num 39 ltac:(member)ltac:(field).
 rewrite Output Select !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 39)).
 case Selector:(is_zero(Store.acc 45758%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 39 _ Logic.eq_refl)(low_low _ (leqnn 39))V2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:39<=65)).
 have Width:size(Store.acc 45792%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite pc_plus_offset size_low.
 rewrite(SLLWArithmeticFacts.SLLWArithmeticFacts.low_zext_le 39 1 (Store.acc 45792%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))ltac:(by rewrite Width))pc_plus_offset(low_low _ (erefl true:39<=64)).
 exact(low_low _ (leqnn 39)).
Qed.
End Actual.
Print Assumptions branch_target.
End DUTBranchResolvedTarget.
