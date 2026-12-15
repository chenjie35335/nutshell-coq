From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCompressedLoadDataTypes ReferenceLDDataShape ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics LoadSignExtensionDirectCone DecoderMaskProjection ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI.
Module ReferenceCLDLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 24313%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 64.
Proof.
 have[T24501 V24501]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,44)24501%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 24501%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true])in V24501.
 have[T24503 V24503]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,42)24503%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 24503%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V24503.
 have[T24505 V24505]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,40)24505%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 24505%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V24505.
 have[T24506 V24506]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,38)24506%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 24506%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V24506.
 have[T24504 V24504]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,39)24504%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24504. cbn[LoFirrtl.type_of_fexpr]in V24504.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24506 in V24504.
 cbn[LoFirrtl.type_of_fexpr]in T24504. 
 have[T24502 V24502]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,41)24502%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24502. cbn[LoFirrtl.type_of_fexpr]in V24502.
 rewrite T24504 in V24502.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24505 V24504 in V24502.
 cbn[LoFirrtl.type_of_fexpr]in T24502. rewrite T24504 in T24502.
 have[T24500 V24500]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,43)24500%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24500. cbn[LoFirrtl.type_of_fexpr]in V24500.
 rewrite T24502 in V24500.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24503 V24502 in V24500.
 cbn[LoFirrtl.type_of_fexpr]in T24500. rewrite T24502 in T24500.
 have[T24313 V24313]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,45)24313%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24313. cbn[LoFirrtl.type_of_fexpr]in V24313.
 rewrite T24500 in V24313.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24501 V24500 in V24313.
 cbn[LoFirrtl.type_of_fexpr]in T24313. rewrite T24500 in T24313.
 exact V24313.
Qed.
Theorem actual_leaf:(Store.acc 24307%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 24319%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[RawType RawWidth]:=ReferenceLDDataShape.ReferenceLDDataShape.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 24507%num 24319%num 2 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,36)24507%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,37)24315%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type3 view 24507%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 24315%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 24507%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 24315%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 24319%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(328,62)24314%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type6 view 24315%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 24314%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 24315%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 24319%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=64 by rewrite /ReferenceLDDataShape.ReferenceLDDataShape.read_shift size_shrB RawWidth.
 change((Store.acc 24314%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 24319%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(328,63)24312%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 24314%num Logic.eq_refl) (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 24313%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 24312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 24314%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24313%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 24310%num 24312%num 63 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(328,64)24310%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 64 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 64 _ (ones 64) Logic.eq_refl)Shift in Payload.
 have[_ Alias]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 24309%num 24310%num 63 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(328,66)24309%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(328,67)24307%num 24309%num 64 Logic.eq_refl Logic.eq_refl (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 24309%num Logic.eq_refl))Alias -(@low_as_extract 64 _ Logic.eq_refl) Payload !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). by rewrite -{1}ShiftWidth low_size.
Qed.
End Actual.
End ReferenceCLDLoadDataShape.
