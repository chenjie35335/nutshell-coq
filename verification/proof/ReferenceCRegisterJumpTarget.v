From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead ReferenceComparisonArithmetic ReferenceRFStandardSourceLeaves.
Module ReferenceCRegisterJumpTarget.





Inductive operation:=CJR|CJALR.
Definition alias op:VarOrder.T:=match op with CJR=>26811%num|CJALR=>26800%num end.
Definition high op:VarOrder.T:=match op with CJR=>26810%num|CJALR=>26799%num end.
Definition target op:VarOrder.T:=match op with CJR=>26804%num|CJALR=>26792%num end.
Definition alias_position op:=match op with CJR=>(307,91)|CJALR=>(307,100)end.
Definition high_position op:=match op with CJR=>(307,92)|CJALR=>(307,101)end.
Definition target_position op:=match op with CJR=>(307,93)|CJALR=>(307,102)end.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_target op:
 Store.acc(target op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]++extract 63 1(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have TS:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[NT[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(190,111)20102%num _ Logic.eq_refl Logic.eq_refl.
 have Width:size(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite Sink -NT TS NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TA Alias]:=ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(alias op)20102%num
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(alias_position op)(alias op)(@Eref VarOrder.T 20102%num)ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity))TS.
 rewrite -(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low 64 _) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Alias.
 have[TH High]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(high_position op)(high op)(@Eprim_unop VarOrder.T(Uextr 63 1)(@Eref VarOrder.T(alias op)))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity))Logic.eq_refl.
 change(TE.vtyp(high op)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 63)in TH.
 change(Store.acc(high op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 63)(extract 63 1(Store.acc(alias op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in High.
 rewrite Alias (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 63 1 _))in High.
 have[_ Target]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(target_position op)(target op)(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T(high op))(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity))Logic.eq_refl.
 rewrite value_binary in Target. cbn[LoFirrtl.type_of_fexpr]in Target.
 rewrite TH NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Target.
 change(Store.acc(target op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)([::false]++Store.acc(high op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Target.
 rewrite Target High. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite seq.size_cat /= size_extract.
Qed.
Theorem target_bit_zero op:head true(Store.acc(target op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. by rewrite(actual_target op). Qed.
End Actual.
Print Assumptions actual_target.
Print Assumptions target_bit_zero.
End ReferenceCRegisterJumpTarget.
