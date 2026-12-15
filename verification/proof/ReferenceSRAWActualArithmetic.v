From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFIndexedRead SRAWArithmeticFacts Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module ReferenceSRAWActualArithmetic.






Definition calculate:=NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 29129%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have E0:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,27)29140%num _ Logic.eq_refl Logic.eq_refl.
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E0 Logic.eq_refl.
 have E1:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,28)29139%num _ Logic.eq_refl Logic.eq_refl.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E1 Logic.eq_refl.
 have E2:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,29)29137%num _ Logic.eq_refl Logic.eq_refl.
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E2 Logic.eq_refl.
 have E3:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,30)29138%num _ Logic.eq_refl Logic.eq_refl.
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E3 Logic.eq_refl.
 have E4:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,31)29136%num _ Logic.eq_refl Logic.eq_refl.
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E4 Logic.eq_refl.
 have E5:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,32)29135%num _ Logic.eq_refl Logic.eq_refl.
 have[T5 V5]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E5 Logic.eq_refl.
 have E6:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,33)29131%num _ Logic.eq_refl Logic.eq_refl.
 have[T6 V6]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ E6 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0.
 change(Store.acc 29139%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 29140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T1.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite V0 Extract !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))(low_low _ (leqnn 32))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T1 in T2,V2.
 change(Store.acc 29137%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fsint 32)(Store.acc 29139%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 rewrite V1(NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.signed_fit 32 _ (size_low _ _))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite RT in T3,V3. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V3.
 change(Store.acc 29136%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(extract 4 0(Store.acc 29138%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 cbn[LoFirrtl.type_of_fexpr]in T4.
 rewrite V3 Extract !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:5<=64))(low_low _ (leqnn 5))in V4.
 rewrite value_binary in V5. cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T2 T4 in T5,V5. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V2 V4 in V5.
 have ShiftWidth:size(LoFirrtl.ebinop_op Bdshr (Fsint 32) (Fuint 5) (low 32 (Store.acc 20102%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) (low 5 (Store.acc 22466%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=32 by rewrite /LoFirrtl.ebinop_op size_sarB size_low.
 rewrite(NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.signed_fit 32 _ ShiftWidth)in V5.
 cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T5 in T6,V6.
 change(Store.acc 29131%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(Store.acc 29135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V6.
 have IW:size(Store.acc 29131%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[TO Word]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)29131%num 29134%num 29133%num 29132%num 29130%num T6 IW
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,34)29134%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,35)29133%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,36)29132%num _ Logic.eq_refl Logic.eq_refl)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,37)29130%num _ Logic.eq_refl Logic.eq_refl).
 have EO:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(285,38)29129%num _ Logic.eq_refl Logic.eq_refl.
 have[_ VO]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ EO Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in VO. rewrite TO NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in VO.
 rewrite VO Word V6 V5 /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 32)).
 change (low 64 (NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate (Store.acc 20102%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 22466%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) = NutProof.SRAWArithmeticFacts.SRAWArithmeticFacts.calculate (Store.acc 20102%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (Store.acc 22466%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 exact(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 _).
Qed.
End ReferenceSRAWActualArithmetic.
