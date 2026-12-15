From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceDIVCoreArithmetic ReferenceDIVOverflowCompatibility MDUDividerAbsoluteValue.
Module ReferenceDIVOverflowConstants.





Definition negative_literal:bits:=zeros 31++ones 33.
Lemma negated_literal:negB negative_literal=NutProof.ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.erroneous_minimum.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma negated_constant literal neg tail:
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)literal
 (@Ecast VarOrder.T AsUInt(@Ecast VarOrder.T AsSInt(@Econst VarOrder.T(Fuint 64)negative_literal))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)neg
 (@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T literal)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tail
 (@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T neg)) ->
 Store.acc tail(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.erroneous_minimum.
Proof.
 move=>E0 E1 E2.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E0 Logic.eq_refl.
 change(TE.vtyp literal(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T0.
 change(Store.acc literal(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=negative_literal)in V0.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E1 Logic.eq_refl.
 rewrite value_binary in V1. cbn[LoFirrtl.type_of_fexpr]in T1,V1.
 rewrite T0 in T1,V1. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V1.
 change(Store.acc neg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(LoFirrtl.subB_ext(zeros 1)(Store.acc literal(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 have[_ V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E2 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V2. rewrite T1 in V2.
 have Width:size(Store.acc neg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite V1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc tail(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc neg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc neg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 rewrite V2 Width V1 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 rewrite(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.extended_negate (Store.acc literal(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ltac:(rewrite V0 /negative_literal size_cat size_zeros size_ones;reflexivity)).
 by rewrite V0 negated_literal.
Qed.
Theorem comparison_constant:Store.acc 23177%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.erroneous_minimum.
Proof.
 exact(negated_constant 23180%num 23179%num 23177%num
 (NutProof.ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.equation view 9 lo_module_0_stmt_43203 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.equation view 10 lo_module_0_stmt_43204 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.equation view 11 lo_module_0_stmt_43205 Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem result_constant:Store.acc 23169%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.erroneous_minimum.
Proof.
 exact(negated_constant 23172%num 23171%num 23169%num
 (NutProof.ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.equation view 18 lo_module_0_stmt_43212 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.equation view 19 lo_module_0_stmt_43213 Logic.eq_refl Logic.eq_refl)
 (NutProof.ReferenceDIVCoreArithmetic.ReferenceDIVCoreArithmetic.equation view 20 lo_module_0_stmt_43214 Logic.eq_refl Logic.eq_refl)).
Qed.
End Actual.
Print Assumptions comparison_constant.
Print Assumptions result_constant.
End ReferenceDIVOverflowConstants.
