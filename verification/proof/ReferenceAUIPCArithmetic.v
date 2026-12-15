From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTAdd64Cone.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceArchitecturalPCBindings ReferenceComparisonArithmetic ReferenceBitwiseImmediatePaths.
Module ReferenceAUIPCArithmetic.




Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_value:
 Store.acc 33976%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have TW:TE.vtyp 9700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type. cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto. }
 have Alias:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14718%num 9700%num Alias TW.
 have TI:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have AddEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(243,73)33978%num(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 14718%num)(@Eref VarOrder.T 23896%num))Logic.eq_refl Logic.eq_refl.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ AddEq Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP TI in TA,Add. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Add.
 have TailEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(243,74)33977%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 33978%num))Logic.eq_refl Logic.eq_refl.
 have[TT Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ TailEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,Tail. rewrite TA in TT,Tail.
 have Size:size(Store.acc 33978%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 33977%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 33978%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 33978%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 have ResultEq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(243,75)33976%num(@Eref VarOrder.T 33977%num)Logic.eq_refl Logic.eq_refl.
 have[_ Result]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ResultEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Result. rewrite TT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Result.
 rewrite Result Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 reflexivity.
Qed.
Theorem actual_number:
 to_Zpos(Store.acc 33976%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 ((to_Zpos(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))+to_Zpos(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))mod 2^64)%Z.
Proof. rewrite actual_value. exact(dut_add64_modular_value _ _). Qed.
End Actual.
End ReferenceAUIPCArithmetic.
