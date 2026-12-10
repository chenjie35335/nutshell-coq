From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceImmediateMuxSemantics.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equation position sink body :
 reference_type_position_statement position=@Snode VarOrder.T sink body ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof.
 move=>Same Valid.
 have Member:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid. rewrite Same in Member.
 apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply type_source_snode_pending. exact Member.
Qed.
Lemma inactive_mux position sink guard left right lw width :
 reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint lw ->
 TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 maxn lw width=width ->
 Nat.max lw width=width ->
 is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid LeftType RightType TypeMaximum Maximum Zero.
 have Equation:=equation position sink _ Same Valid.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Equation (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeftType RightType TypeMaximum in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Maximum Zero subnn zext0 in Value.
 exact Value.
Qed.
Lemma active_mux position sink guard left right width :
 reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid LeftType RightType Active.
 have Equation:=equation position sink _ Same Valid.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Equation (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeftType RightType maxnn in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id Active subnn zext0 in Value.
 exact Value.
Qed.
End Actual.
Print Assumptions inactive_mux.
Print Assumptions active_mux.
End ReferenceImmediateMuxSemantics.
