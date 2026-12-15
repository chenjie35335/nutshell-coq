From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceDIVWCoreArithmetic SignedWordOverflowConstant.
Module ReferenceDIVWOverflowConstants.





Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma negated_constant literal neg tail:
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)literal
 (@Ecast VarOrder.T AsUInt(@Ecast VarOrder.T AsSInt(@Econst VarOrder.T(Fuint 32)NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)neg
 (@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T literal)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tail
 (@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T neg)) ->
 Store.acc tail(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word.
Proof.
 move=>E0 E1 E2.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E0 Logic.eq_refl.
 change(TE.vtyp literal(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32)in T0.
 change(Store.acc literal(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word)in V0.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E1 Logic.eq_refl.
 rewrite value_binary in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1.
 rewrite T0 in T1,V1. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V0 in V1.
 change(Store.acc neg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 31++[::true;true])in V1.
 have[_ V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E2 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V2. rewrite T1 in V2.
 change(Store.acc tail(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc neg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc neg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 rewrite V2 V1. reflexivity.
Qed.
Theorem comparison_constant:Store.acc 22741%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word.
Proof.
 exact(negated_constant 22744%num 22743%num 22741%num
 (NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 10 lo_module_0_stmt_43626 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 11 lo_module_0_stmt_43627 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 12 lo_module_0_stmt_43628 Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem result_constant:Store.acc 22733%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word.
Proof.
 exact(negated_constant 22736%num 22735%num 22733%num
 (NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 17 lo_module_0_stmt_43633 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 18 lo_module_0_stmt_43634 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 19 lo_module_0_stmt_43635 Logic.eq_refl Logic.eq_refl)).
Qed.
End Actual.
Print Assumptions comparison_constant.
Print Assumptions result_constant.
End ReferenceDIVWOverflowConstants.
