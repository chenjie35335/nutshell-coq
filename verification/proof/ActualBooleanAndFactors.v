From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module ActualBooleanAndFactors.



Theorem active_factors {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink left right:
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\is_zero(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>TL TR Equation Active. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 split.
 - case Zero:(is_zero(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Off:is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left _ _ _ _ Zero). }
   rewrite Active in Off. discriminate Off.
 - case Zero:(is_zero(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Off:is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Zero). }
   rewrite Active in Off. discriminate Off.
Qed.
End ActualBooleanAndFactors.
