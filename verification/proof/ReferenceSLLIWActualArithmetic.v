From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead ReferenceBitwiseImmediatePaths SLLWArithmeticFacts Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceSLLIWActualArithmetic.





Definition calculate:=SLLWArithmeticFacts.SLLWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 29948%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have EL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,7)29957%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VL.
 have ELL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,8)29956%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 29956%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29957%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VLL.
 have ERR:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,9)29955%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 29955%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VRR.
 have EA:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,10)29954%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VA.
 have EI:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,11)29950%num _ Logic.eq_refl Logic.eq_refl.
 have[TI VI]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EI Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI.
 change(Store.acc 29950%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29954%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in VI.
 have IW:size(Store.acc 29950%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite VI NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)29950%num 29953%num 29952%num 29951%num 29949%num TI IW
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,12)29953%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,13)29952%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,14)29951%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,15)29949%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,16)29948%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 have Extract5:forall word,extract 4 0 word=low 5 word by move=>word;symmetry;exact(@low_as_extract 5 word Logic.eq_refl).
 rewrite VO Word VI VA VLL VRR VL !Extract !Extract5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=63))!(low_low _ (Logic.eq_refl true:32<=64))!(low_low _ (leqnn 5)).
 change (low 64 (NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshl (Fuint 32) (Fuint 5) (low 32 (Store.acc 20102%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) (low 5 (Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))) = NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.ebinop_op Bdshl (Fuint 32) (Fuint 5) (low 32 (Store.acc 20102%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) (low 5 (Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSLLIWActualArithmetic.
