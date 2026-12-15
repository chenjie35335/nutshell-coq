From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCBGuardExclusion ReferenceJumpExplicitPC ReferenceJALImmediateEven ReferenceJumpAlignmentWhenC ReferenceImmediateMuxSemantics ReferenceArchitecturalPCStep ReferenceArchitecturalPCBindings ReferenceComparisonArithmetic ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI ReferenceBitwiseImmediatePaths.
Module ReferenceCBTargetArithmetic.





Definition target op:VarOrder.T:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26747%num|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26693%num end.
Definition add_node op:VarOrder.T:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26749%num|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26695%num end.
Definition add_position op:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>(308,22)|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>(308,72)end.
Definition tail_position op:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>(308,23)|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>(308,73)end.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_target op:
 Store.acc (target op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have TW:TE.vtyp 9700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type. cbn[ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto. }
 have Alias:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(apply ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14718%num 9700%num Alias TW.
 have TI:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have NAdd:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(add_position op)(add_node op)(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 14718%num)(@Eref VarOrder.T 23896%num))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NAdd Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP TI in TA,Add. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Add.
 have NTail:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(tail_position op)(target op)(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T(add_node op)))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity).
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NTail Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc (add_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc (target op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc (add_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc (add_node op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)). reflexivity.
Qed.
End Actual.
Print Assumptions actual_target.
End ReferenceCBTargetArithmetic.
