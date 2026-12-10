From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTMemoryReportDataZeroOpaqueBindings ParameterizedRFTransitionCone.
Module DUTMemoryStoreDoubleDataFacts.
Lemma extract64 word:extract 63 0 word=low 64 word.
Proof. unfold extract. change(high 64(low 64 word)=low 64 word). rewrite -{1}(size_low 64 word). exact(high_size _). Qed.
Lemma extract_fit64 word:extract 63 0(LoCircuit.LoCircuit.fit(Fuint 64)word)=LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. rewrite extract64 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:64<=64)). reflexivity. Qed.
Lemma or_zero_fit word:orB(zeros 64)(LoCircuit.LoCircuit.fit(Fuint 64)word)=LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. have Width:size(LoCircuit.LoCircuit.fit(Fuint 64)word)=64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Z:=or0B(LoCircuit.LoCircuit.fit(Fuint 64)word). rewrite Width in Z. exact Z. Qed.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(proj1(List.Forall_forall _ _)(DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.equations view)_ Member). Qed.
Lemma reference sink source:
 TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 List.In(@Snode VarOrder.T sink(@Eref VarOrder.T source))DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Typ Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma mux_refs sink guard lhs rhs:
 TE.vtyp lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 TE.vtyp rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>LT RT Guard Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 in Value;try (cbn[LoFirrtl.type_of_fexpr];assumption).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value. exact Value.
Qed.
Lemma mux_literal sink guard lhs flag:
 TE.vtyp lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Econst VarOrder.T(Fuint 1)[::false])))DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=if flag then LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 64.
Proof.
 move=>LT Guard Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Guard in Value.
 destruct flag.
 - change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value. rewrite zext0 in Value. exact Value.
 - exact Value.
Qed.
Lemma or_value sink lhs rhs:
 TE.vtyp lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 TE.vtyp rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(orB(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc rhs(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>LT RT Member. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)(erefl true).
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(orB(zext 0(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext 0(Store.acc rhs(ActualRegisterLane.ActualRegisterLane.lane_store view)))))in Value.
 rewrite !zext0 in Value. exact Value.
Qed.
End Actual.
End DUTMemoryStoreDoubleDataFacts.
