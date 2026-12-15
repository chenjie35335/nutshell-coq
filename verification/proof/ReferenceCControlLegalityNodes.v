From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves RVCFamilyGuards.
Module ReferenceCControlLegalityNodes.
Local Opaque extract low.
Lemma neq_zero5 word:size word= 5 ->LoFirrtl.binop_bcmp Bneq word[::false]=[::word!=zeros 5].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Lemma neq_zero6 word:size word= 6 ->LoFirrtl.binop_bcmp Bneq word[::false]=[::word!=zeros 6].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Lemma neq_zero8 word:size word= 8 ->LoFirrtl.binop_bcmp Bneq word[::false]=[::word!=zeros 8].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Lemma neq_two5 word:size word= 5 ->LoFirrtl.binop_bcmp Bneq word[::false;true]=[::word!=from_nat 5 2].
Proof. move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let word:=Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Lemma type_40426:TE.vtyp 40426%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,68) 40426%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40426:Store.acc 40426%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40426%num 14936%num 11 7 (187,68) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40424:TE.vtyp 40424%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,69) 40424%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40426 in T. exact T.
Qed.
Lemma value_40424:Store.acc 40424%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,69) 40424%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40426 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40426 in Value.
 change(Store.acc 40424%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
Lemma type_40422:TE.vtyp 40422%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,76) 40422%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. exact T.
Qed.
Lemma value_40422:Store.acc 40422%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 word.
Proof.
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40422%num 14936%num 11 7 (187,76) Logic.eq_refl Logic.eq_refl).
Qed.
Lemma type_40420:TE.vtyp 40420%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have[T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,77) 40420%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T. rewrite ?type_40422 in T. exact T.
Qed.
Lemma value_40420:Store.acc 40420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(extract 11 7 word)!= zeros 5].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (187,77) 40420%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite type_40422 in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 rewrite value_40422 in Value.
 change(Store.acc 40420%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(extract 11 7 word)[::false]))in Value.
 have Width:size(extract 11 7 word)= 5 by rewrite size_extract.
 rewrite(neq_zero5 _ Width)in Value.
 by case:((extract 11 7 word)!= zeros 5)in Value|-*.
Qed.
End Actual.
End ReferenceCControlLegalityNodes.
