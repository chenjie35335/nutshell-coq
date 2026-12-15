From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCompressedLoadDataTypes ReferenceLDDataShape ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics LoadSignExtensionDirectCone DecoderMaskProjection ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI.
Module ReferenceCLWSPLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 27897%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(ones 32)(zeros 32).
Proof.
 have[T28084 V28084]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,16)28084%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 28084%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V28084.
 have[T28086 V28086]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,14)28086%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 28086%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true])in V28086.
 have[T28088 V28088]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,12)28088%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 28088%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V28088.
 have[T28089 V28089]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,10)28089%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 28089%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V28089.
 have[T28087 V28087]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,11)28087%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V28087. cbn[LoFirrtl.type_of_fexpr]in V28087.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28089 in V28087.
 cbn[LoFirrtl.type_of_fexpr]in T28087. 
 have[T28085 V28085]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,13)28085%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V28085. cbn[LoFirrtl.type_of_fexpr]in V28085.
 rewrite T28087 in V28085.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28088 V28087 in V28085.
 cbn[LoFirrtl.type_of_fexpr]in T28085. rewrite T28087 in T28085.
 have[T28083 V28083]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,15)28083%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V28083. cbn[LoFirrtl.type_of_fexpr]in V28083.
 rewrite T28085 in V28083.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28086 V28085 in V28083.
 cbn[LoFirrtl.type_of_fexpr]in T28083. rewrite T28085 in T28083.
 have[T27897 V27897]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,17)27897%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27897. cbn[LoFirrtl.type_of_fexpr]in V27897.
 rewrite T28083 in V27897.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28084 V28083 in V27897.
 cbn[LoFirrtl.type_of_fexpr]in T27897. rewrite T28083 in T27897.
 exact V27897.
Qed.
Theorem actual_leaf:(Store.acc 27890%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=sext 32(low 32(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 27902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have[RawType RawWidth]:=ReferenceLDDataShape.ReferenceLDDataShape.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 28090%num 27902%num 2 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,8)28090%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(295,9)27899%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type3 view 28090%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 27899%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 28090%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 27899%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 27902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,34)27898%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type6 view 27899%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 27898%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 27899%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 27902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=64 by rewrite /ReferenceLDDataShape.ReferenceLDDataShape.read_shift size_shrB RawWidth.
 change((Store.acc 27898%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 27902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,35)27896%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 27898%num Logic.eq_refl) (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 27897%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 27896%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 27898%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 27897%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 27892%num 27896%num 31 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,36)27892%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 32 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 32 _ (cat(ones 32)(zeros 32)) Logic.eq_refl)Shift in Payload.
 have PayloadWidth:size(Store.acc 27892%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite Payload size_low.
 have[CatType Cat]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::]_ _ 27892%num 27895%num 27894%num 27893%num 27891%num 31 32 PayloadType PayloadWidth (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,37)27895%num _ Logic.eq_refl Logic.eq_refl) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,38)27894%num _ Logic.eq_refl Logic.eq_refl) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,39)27893%num _ Logic.eq_refl Logic.eq_refl) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,40)27891%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(297,41)27890%num 27891%num 64 Logic.eq_refl Logic.eq_refl CatType)Cat Payload. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext size_low.
Qed.
End Actual.
End ReferenceCLWSPLoadDataShape.
