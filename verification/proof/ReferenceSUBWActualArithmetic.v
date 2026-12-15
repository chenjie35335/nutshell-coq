From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead SUBWArithmeticFacts Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceSUBWActualArithmetic.





Definition calculate:=SUBWArithmeticFacts.SUBWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 29214%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have EL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,73)29225%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,75)29224%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,74)29223%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 29223%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29225%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,76)29222%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 29222%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29224%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VRR.
 have EA:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,77)29221%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,78)29220%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 29221%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=33 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 29220%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc 29221%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 29221%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=33))in VT.
 have EI:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,79)29216%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 29216%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29220%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 29216%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)29216%num 29219%num 29218%num 29217%num 29215%num TI IW
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,80)29219%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,81)29218%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,82)29217%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,83)29215%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(284,84)29214%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VLL VRR VL VR !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))SUBWArithmeticFacts.SUBWArithmeticFacts.low32_sub.
 unfold calculate,SUBWArithmeticFacts.SUBWArithmeticFacts.calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate.
 have SW:size(subB(low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=32 by rewrite size_subB !size_low ?minnn.
 have Keep:low 32(subB(low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=subB(low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) by rewrite -{1}SW low_size.
 rewrite Keep.
 have Width:size(sext 32(subB(low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))))=64 by rewrite size_sext size_subB !size_low ?minnn.
 rewrite -{1}Width low_size. reflexivity.
Qed.
End ReferenceSUBWActualArithmetic.
