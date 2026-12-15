From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead SUBWArithmeticFacts Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceCSUBWActualArithmetic.
Definition calculate:=SUBWArithmeticFacts.SUBWArithmeticFacts.calculate.
Lemma boolean_member (T:eqType)(x:T)xs : x \in xs -> List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 23580%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 23626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23591%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 23626%num ltac:(apply boolean_member;vm_compute;reflexivity).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 23591%num ltac:(apply boolean_member;vm_compute;reflexivity).
 have EL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,20)23625%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,55)23590%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,21)23589%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 23589%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 23625%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,56)23588%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 23588%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 23590%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in VRR.
 have EA:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,57)23587%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,58)23583%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 23587%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=33 by rewrite VA ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 23583%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc 23587%num(ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 23587%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=33))in VT.
 have IW:size(Store.acc 23583%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite VT size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)23583%num 23586%num 23585%num 23584%num 23582%num TT IW
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,59)23586%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,60)23585%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,61)23584%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,62)23582%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(334,63)23580%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VT VLL VRR VL VR !Extract /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))SUBWArithmeticFacts.SUBWArithmeticFacts.low32_sub.
 unfold calculate,SUBWArithmeticFacts.SUBWArithmeticFacts.calculate,Word32SignExtensionFacts.Word32SignExtensionFacts.calculate.
 have SW:size(subB(low 32(Store.acc 23626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 23591%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=32 by rewrite size_subB !size_low ?minnn.
 have Keep:low 32(subB(low 32(Store.acc 23626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 23591%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=subB(low 32(Store.acc 23626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 23591%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) by rewrite -{1}SW low_size.
 rewrite Keep.
 have Width:size(sext 32(subB(low 32(Store.acc 23626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 23591%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))=64 by rewrite size_sext size_subB !size_low ?minnn.
 rewrite -{1}Width low_size. reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceCSUBWActualArithmetic.
