From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane LoExpressionFacts ParameterizedRFTransitionCone ReferenceComparisonArithmetic ReferenceImmediateMuxSemantics ReferenceRFIndexedRead.



Module ReferenceBranchActualComparison.





Definition operation n:=nth Beq[::Beq;Bneq;Blt;Bgeq;Blt;Bgeq]n.
Definition operand_type n:=if (n==2)||(n==3)then Fsint 64 else Fuint 64.
Definition taken_node n:VarOrder.T:=nth 32880%num[::32880%num;32855%num;32830%num;32780%num;32805%num;32755%num]n.
Definition compare n left right:=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp(operation n))(operand_type n)(operand_type n)(low 64 left)(low 64 right)).
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma taken_0:Store.acc 32880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=compare 0(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[TLeft VLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36151%num 20102%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,43)36151%num _ Logic.eq_refl Logic.eq_refl)LeftType.
 have RightType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[TRight VRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36150%num 22466%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,44)36150%num _ Logic.eq_refl Logic.eq_refl)RightType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,45)32880%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TLeft TRight VLeft VRight in Value.
 exact Value.
Qed.
Lemma taken_1:Store.acc 32855%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=compare 1(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[TLeft VLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36169%num 20102%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,23)36169%num _ Logic.eq_refl Logic.eq_refl)LeftType.
 have RightType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[TRight VRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36168%num 22466%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,24)36168%num _ Logic.eq_refl Logic.eq_refl)RightType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,25)32855%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TLeft TRight VLeft VRight in Value.
 exact Value.
Qed.
Lemma taken_2:Store.acc 32830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=compare 2(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[UTLeft UVLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36189%num 20102%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,1)36189%num _ Logic.eq_refl Logic.eq_refl)LeftType.
 have WidthLeft:size(Store.acc 36189%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite UVLeft size_low.
 have[TLeft VLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.sint_cast choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36187%num 36189%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,2)36187%num _ Logic.eq_refl Logic.eq_refl)UTLeft WidthLeft.
 rewrite UVLeft in VLeft.
 have RightType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[UTRight UVRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36188%num 22466%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,3)36188%num _ Logic.eq_refl Logic.eq_refl)RightType.
 have WidthRight:size(Store.acc 36188%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite UVRight size_low.
 have[TRight VRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.sint_cast choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36186%num 36188%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,4)36186%num _ Logic.eq_refl Logic.eq_refl)UTRight WidthRight.
 rewrite UVRight in VRight.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(225,5)32830%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TLeft TRight VLeft VRight in Value.
 exact Value.
Qed.
Lemma taken_3:Store.acc 32780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=compare 3(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[UTLeft UVLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36227%num 20102%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,87)36227%num _ Logic.eq_refl Logic.eq_refl)LeftType.
 have WidthLeft:size(Store.acc 36227%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite UVLeft size_low.
 have[TLeft VLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.sint_cast choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36225%num 36227%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,88)36225%num _ Logic.eq_refl Logic.eq_refl)UTLeft WidthLeft.
 rewrite UVLeft in VLeft.
 have RightType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[UTRight UVRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36226%num 22466%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,89)36226%num _ Logic.eq_refl Logic.eq_refl)RightType.
 have WidthRight:size(Store.acc 36226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite UVRight size_low.
 have[TRight VRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.sint_cast choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36224%num 36226%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,90)36224%num _ Logic.eq_refl Logic.eq_refl)UTRight WidthRight.
 rewrite UVRight in VRight.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,91)32780%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TLeft TRight VLeft VRight in Value.
 exact Value.
Qed.
Lemma taken_4:Store.acc 32805%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=compare 4(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[TLeft VLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36207%num 20102%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,109)36207%num _ Logic.eq_refl Logic.eq_refl)LeftType.
 have RightType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[TRight VRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36206%num 22466%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,110)36206%num _ Logic.eq_refl Logic.eq_refl)RightType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,111)32805%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TLeft TRight VLeft VRight in Value.
 exact Value.
Qed.
Lemma taken_5:Store.acc 32755%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=compare 5(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[TLeft VLeft]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36245%num 20102%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,33)36245%num _ Logic.eq_refl Logic.eq_refl)LeftType.
 have RightType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[TRight VRight]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)36244%num 22466%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,66)36244%num _ Logic.eq_refl Logic.eq_refl)RightType.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(224,67)32755%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TLeft TRight VLeft VRight in Value.
 exact Value.
Qed.
Theorem actual_taken n:n<6 ->Store.acc(taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=compare n(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact taken_0.
 - exact taken_1.
 - exact taken_2.
 - exact taken_3.
 - exact taken_4.
 - exact taken_5.
Qed.
End Actual.
Print Assumptions actual_taken.
End ReferenceBranchActualComparison.
