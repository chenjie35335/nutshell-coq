From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone.
Module ReferenceMemoryStoresImmediateNodes.
Lemma active_constant_tail {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)position sink guard source width literal:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint width)literal)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid Typ Active.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Same Valid.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ Eq(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ maxnn !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id Active subnn zext0 in Value. exact Value.
Qed.
End ReferenceMemoryStoresImmediateNodes.
