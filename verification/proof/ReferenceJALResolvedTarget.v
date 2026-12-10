From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceJALImmediateEven ReferenceJumpAlignmentWhenC ReferenceImmediateMuxSemantics ReferenceArchitecturalPCStep ReferenceArchitecturalPCBindings ReferenceComparisonArithmetic ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI ReferenceBitwiseImmediatePaths.
Module ReferenceJALResolvedTarget.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_target:
 Store.acc 33122%num(A.lane_store view)=low 64(LoFirrtl.addB_ext(Store.acc 14718%num(A.lane_store view))(Store.acc 23896%num(A.lane_store view))).
Proof.
 have TW:TE.vtyp 9700%num(V.view_types view)=Fuint 64.
 { apply ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type. cbn[ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto. }
 have Alias:=V.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(apply ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](V.view_types view)(A.lane_store view)14718%num 9700%num Alias TW.
 have TI:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have NAdd:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(249,125)33127%num _ Logic.eq_refl Logic.eq_refl.
 have[TA Add]:=P.node_legacy choices phase[::]_ _ _ _ NAdd Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP TI in TA,Add. rewrite !P.value_ref in Add.
 have NTail:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(249,126)33122%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Tail]:=P.node_legacy choices phase[::]_ _ _ _ NTail Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc 33127%num(A.lane_store view))=65 by rewrite Add P.fit_uint_low size_low.
 change(Store.acc 33122%num(A.lane_store view)=C.fit(Fuint 64)(low(size(Store.acc 33127%num(A.lane_store view))-1)(Store.acc 33127%num(A.lane_store view))))in Tail.
 rewrite Tail Size Add !P.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)). reflexivity.
Qed.
End Actual.
Print Assumptions actual_target.
End ReferenceJALResolvedTarget.
