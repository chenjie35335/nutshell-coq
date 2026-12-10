From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead ReferenceBitwiseImmediatePaths SRLWArithmeticFacts Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceSRLIWActualArithmetic.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Definition calculate:=SRLWArithmeticFacts.SRLWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 29868%num(L.lane_store view)=calculate(Store.acc 20102%num(L.lane_store view))(Store.acc 23896%num(L.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num Logic.eq_refl.
 have EL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,85)29876%num _ Logic.eq_refl Logic.eq_refl.
 have[TL VL]:=P.node_legacy choices phase[::]_ _ _ _ EL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TL,VL. rewrite LT in TL,VL. rewrite P.value_ref in VL.
 have ELL:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,86)29875%num _ Logic.eq_refl Logic.eq_refl.
 have[TLL VLL]:=P.node_legacy choices phase[::]_ _ _ _ ELL Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TLL.
 change(Store.acc 29875%num(L.lane_store view)=C.fit(Fuint 32)(extract 31 0(Store.acc 29876%num(L.lane_store view))))in VLL.
 have ERR:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,87)29874%num _ Logic.eq_refl Logic.eq_refl.
 have[TRR VRR]:=P.node_legacy choices phase[::]_ _ _ _ ERR Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TRR.
 change(Store.acc 29874%num(L.lane_store view)=C.fit(Fuint 5)(extract 4 0(Store.acc 23896%num(L.lane_store view))))in VRR.
 have EA:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,88)29870%num _ Logic.eq_refl Logic.eq_refl.
 have[TA VA]:=P.node_legacy choices phase[::]_ _ _ _ EA Logic.eq_refl.
 rewrite value_binary in VA. cbn[LoFirrtl.type_of_fexpr]in TA,VA. rewrite TLL TRR in TA,VA. rewrite !P.value_ref in VA.
 have TI:=TA.
 have IW:size(Store.acc 29870%num(L.lane_store view))=32.
 { by rewrite VA P.fit_uint_low size_low. }
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](V.view_types view)(L.lane_store view)29870%num 29873%num 29872%num 29871%num 29869%num TI IW
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,89)29873%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,90)29872%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,91)29871%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,92)29869%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(279,93)29868%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=P.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO P.value_ref in VO.
 have Extract:forall word,extract 31 0 word=low 32 word.
 { move=>word. symmetry. exact(@low_as_extract 32 word Logic.eq_refl). }
 have Extract5:forall word,extract 4 0 word=low 5 word by move=>word;symmetry;exact(@low_as_extract 5 word Logic.eq_refl).
 rewrite VO Word VA VLL VRR VL !Extract !Extract5 /W.calculate !P.fit_uint_low
 !(low_low _ (leqnn 32))!(low_low _ (Logic.eq_refl true:32<=64))!(low_low _ (leqnn 5)).
 change (low 64 (W.calculate (LoFirrtl.ebinop_op Bdshr (Fuint 32) (Fuint 5) (low 32 (Store.acc 20102%num (L.lane_store view))) (low 5 (Store.acc 23896%num (L.lane_store view))))) = W.calculate (LoFirrtl.ebinop_op Bdshr (Fuint 32) (Fuint 5) (low 32 (Store.acc 20102%num (L.lane_store view))) (low 5 (Store.acc 23896%num (L.lane_store view))))).
 exact(W.low64 _).
Qed.
End ReferenceSRLIWActualArithmetic.
