From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCompressedLoadDataTypes ReferenceLDDataShape ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics LoadSignExtensionDirectCone DecoderMaskProjection ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI.
Module ReferenceCLDSPLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 24886%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 64.
Proof.
 have[T25073 V25073]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,98)25073%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 25073%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true])in V25073.
 have[T25075 V25075]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,96)25075%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 25075%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V25075.
 have[T25077 V25077]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,94)25077%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 25077%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V25077.
 have[T25078 V25078]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,92)25078%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 25078%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V25078.
 have[T25076 V25076]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,93)25076%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V25076. cbn[LoFirrtl.type_of_fexpr]in V25076.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25078 in V25076.
 cbn[LoFirrtl.type_of_fexpr]in T25076. 
 have[T25074 V25074]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,95)25074%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V25074. cbn[LoFirrtl.type_of_fexpr]in V25074.
 rewrite T25076 in V25074.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25077 V25076 in V25074.
 cbn[LoFirrtl.type_of_fexpr]in T25074. rewrite T25076 in T25074.
 have[T25072 V25072]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,97)25072%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V25072. cbn[LoFirrtl.type_of_fexpr]in V25072.
 rewrite T25074 in V25072.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25075 V25074 in V25072.
 cbn[LoFirrtl.type_of_fexpr]in T25072. rewrite T25074 in T25072.
 have[T24886 V24886]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,99)24886%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24886. cbn[LoFirrtl.type_of_fexpr]in V24886.
 rewrite T25072 in V24886.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25073 V25072 in V24886.
 cbn[LoFirrtl.type_of_fexpr]in T24886. rewrite T25072 in T24886.
 exact V24886.
Qed.
Theorem actual_leaf:(Store.acc 24881%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 24891%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[RawType RawWidth]:=ReferenceLDDataShape.ReferenceLDDataShape.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 25079%num 24891%num 2 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,90)25079%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(320,91)24888%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type3 view 25079%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 24888%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 25079%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 24888%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 24891%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(322,116)24887%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type6 view 24888%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 24887%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 24888%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 24891%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=64 by rewrite /ReferenceLDDataShape.ReferenceLDDataShape.read_shift size_shrB RawWidth.
 change((Store.acc 24887%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 24891%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(322,117)24885%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 24887%num Logic.eq_refl) (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 24886%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 24885%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 24887%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24886%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 24883%num 24885%num 63 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(322,118)24883%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 64 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 64 _ (ones 64) Logic.eq_refl)Shift in Payload.
 have[_ Alias]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 24882%num 24883%num 63 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(322,120)24882%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(322,121)24881%num 24882%num 64 Logic.eq_refl Logic.eq_refl (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 24882%num Logic.eq_refl))Alias -(@low_as_extract 64 _ Logic.eq_refl) Payload !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). by rewrite -{1}ShiftWidth low_size.
Qed.
End Actual.
End ReferenceCLDSPLoadDataShape.
