From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceADDWActualArithmetic.





Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.addB_ext left right).
Lemma low32_add left right:
 low 32(LoFirrtl.addB_ext(low 32 left)(low 32 right))=low 32(LoFirrtl.addB_ext left right).
Proof.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext(low 32 left)(low 32 right))32)
 -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext left right)32) !LoFirrtl.to_Zpos_addB_ext
 -(@to_Zpos_mod_pow2 left 32)-(@to_Zpos_mod_pow2 right 32).
 rewrite -Z.add_mod;[reflexivity|discriminate].
Qed.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 29467%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have EL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,85)29478%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ER:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,87)29477%num _ Logic.eq_refl Logic.eq_refl.
 have[TR VR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ER Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TR,VR. rewrite RT in TR,VR. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VR.
 have ELL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,86)29476%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 29476%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29478%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,88)29475%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 29475%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29477%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VRR.
 have EA:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,89)29474%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have ET:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,90)29473%num _ Logic.eq_refl Logic.eq_refl.
 have[TT VT]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ET Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TT,VT. rewrite TA in TT,VT.
 have SumWidth:size(Store.acc 29474%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=33 by rewrite VA NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 29473%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(low(size(Store.acc 29474%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))-1)(Store.acc 29474%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VT.
 rewrite SumWidth VA !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=33))in VT.
 have EI:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,91)29469%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 29469%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29473%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 29469%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)29469%num 29472%num 29471%num 29470%num 29468%num TI IW
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,92)29472%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,93)29471%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,94)29470%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,95)29468%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(282,96)29467%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 rewrite VO Word VI VT VLL VRR VL VR !Extract /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))low32_add.
 rewrite -(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width(LoFirrtl.addB_ext(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))low_size. reflexivity.
Qed.
End ReferenceADDWActualArithmetic.
