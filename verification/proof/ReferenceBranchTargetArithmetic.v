From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceJALImmediateEven ReferenceJumpAlignmentWhenC ReferenceImmediateMuxSemantics ReferenceArchitecturalPCStep ReferenceArchitecturalPCBindings ReferenceComparisonArithmetic ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI ReferenceBitwiseImmediatePaths.
From NutProof Require ReferenceBranchExplicitPC.

Module ReferenceBranchTargetArithmetic.






Definition target_node n:VarOrder.T:=nth 0%num[::32886%num;32861%num;32836%num;32786%num;32811%num;32761%num]n.
Definition add_node n:VarOrder.T:=nth 0%num[::32888%num;32863%num;32838%num;32788%num;32813%num;32763%num]n.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma add_equation n:n<6 ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(add_node n)(@Eprim_binop VarOrder.T Badd(@Eref VarOrder.T 14718%num)(@Eref VarOrder.T 23896%num)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,105)32888%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,125)32863%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,17)32838%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,57)32788%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,37)32813%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,77)32763%num _ Logic.eq_refl Logic.eq_refl).
Qed.
Lemma tail_equation n:n<6 ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(target_node n)(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T(add_node n))).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,106)32886%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,126)32861%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,18)32836%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,58)32786%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,38)32811%num _ Logic.eq_refl Logic.eq_refl).
 - exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,78)32761%num _ Logic.eq_refl Logic.eq_refl).
Qed.
Theorem actual_target n:n<6 ->
 Store.acc(target_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Bound.
 have TW:TE.vtyp 9700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type. cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto. }
 have Alias:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto).
 have[TP _]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14718%num 9700%num Alias TW.
 have TI:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have[TA Add]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (add_equation n Bound)Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr]in TA,Add.
 rewrite TP TI in TA,Add. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Add.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (tail_equation n Bound)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite TA in Tail.
 have Size:size(Store.acc(add_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65 by rewrite Add NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc(target_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc(add_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc(add_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail Size Add !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (erefl true:64<=65)). reflexivity.
Qed.
End Actual.
Print Assumptions actual_target.
End ReferenceBranchTargetArithmetic.
