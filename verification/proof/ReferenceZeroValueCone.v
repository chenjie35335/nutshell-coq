From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutProof Require ActualRegisterLane.
Module ReferenceZeroValueCone.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma mux_zero sink guard lhs rhs:
 (if is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))then is_zero(Store.acc rhs(ActualRegisterLane.ActualRegisterLane.lane_store view))else is_zero(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Selected Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn [LoFirrtl.type_of_fexpr].
 destruct(TE.vtyp lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));destruct(TE.vtyp rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
 case Guard:(is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected|-*;
 first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Selected)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Selected)].
Qed.
Lemma ref_zero sink source:
 is_zero(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source) ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Zero Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
Lemma connection_zero sink source:
 is_zero(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source) ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Zero[word[Value Sink]]. change(Some(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. rewrite Sink -Same. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
End Actual.
Print Assumptions mux_zero.
Print Assumptions ref_zero.
Print Assumptions connection_zero.
End ReferenceZeroValueCone.
