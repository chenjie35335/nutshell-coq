From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead ReferenceADDWActualArithmetic ReferenceBitwiseImmediatePaths Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceADDIWActualArithmetic.






Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext left right).
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 30256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have EL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,96)30264%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have EA:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,97)30263%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TL RT in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,98)30262%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 30263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=65 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 30262%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 30263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 30263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65))in VT.
 have EI:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,99)30258%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 30258%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 30262%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 30258%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)30258%num 30261%num 30260%num 30259%num 30257%num TI IW
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,100)30261%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,101)30260%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,102)30259%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,103)30257%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,104)30256%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VL !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64)).
 rewrite -(NutProof.ReferenceADDWActualArithmetic.ReferenceADDWActualArithmetic.low32_add(low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (low_low _ (Logic.eq_refl true:32<=64))NutProof.ReferenceADDWActualArithmetic.ReferenceADDWActualArithmetic.low32_add.
 rewrite -(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width(LoFirrtl.addB_ext(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))low_size. reflexivity.
Qed.
End ReferenceADDIWActualArithmetic.
