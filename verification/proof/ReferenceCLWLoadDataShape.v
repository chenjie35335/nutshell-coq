From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCompressedLoadDataTypes ReferenceLDDataShape ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics LoadSignExtensionDirectCone DecoderMaskProjection ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI.
Module ReferenceCLWLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 27276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(ones 32)(zeros 32).
Proof.
 have[T27463 V27463]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,61)27463%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 27463%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V27463.
 have[T27465 V27465]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,59)27465%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 27465%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true])in V27465.
 have[T27467 V27467]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,57)27467%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 27467%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V27467.
 have[T27468 V27468]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,55)27468%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 27468%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false])in V27468.
 have[T27466 V27466]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,56)27466%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27466. cbn[LoFirrtl.type_of_fexpr]in V27466.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27468 in V27466.
 cbn[LoFirrtl.type_of_fexpr]in T27466. 
 have[T27464 V27464]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,58)27464%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27464. cbn[LoFirrtl.type_of_fexpr]in V27464.
 rewrite T27466 in V27464.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27467 V27466 in V27464.
 cbn[LoFirrtl.type_of_fexpr]in T27464. rewrite T27466 in T27464.
 have[T27462 V27462]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,60)27462%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27462. cbn[LoFirrtl.type_of_fexpr]in V27462.
 rewrite T27464 in V27462.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27465 V27464 in V27462.
 cbn[LoFirrtl.type_of_fexpr]in T27462. rewrite T27464 in T27462.
 have[T27276 V27276]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,62)27276%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27276. cbn[LoFirrtl.type_of_fexpr]in V27276.
 rewrite T27462 in V27276.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27463 V27462 in V27276.
 cbn[LoFirrtl.type_of_fexpr]in T27276. rewrite T27462 in T27276.
 exact V27276.
Qed.
Theorem actual_leaf:(Store.acc 27268%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=sext 32(low 32(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 27281%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have[RawType RawWidth]:=ReferenceLDDataShape.ReferenceLDDataShape.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 27469%num 27281%num 2 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,53)27469%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,54)27278%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type3 view 27469%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 27278%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 27469%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 27278%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 27281%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(303,79)27277%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type6 view 27278%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 27277%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 27278%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 27281%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=64 by rewrite /ReferenceLDDataShape.ReferenceLDDataShape.read_shift size_shrB RawWidth.
 change((Store.acc 27277%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 27281%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 24316%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(303,80)27275%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 27277%num Logic.eq_refl) (ReferenceCompressedLoadDataTypes.ReferenceCompressedLoadDataTypes.type64 view 27276%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 27275%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 27277%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 27276%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 27271%num 27275%num 31 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(303,81)27271%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 32 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 32 _ (cat(ones 32)(zeros 32)) Logic.eq_refl)Shift in Payload.
 have PayloadWidth:size(Store.acc 27271%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite Payload size_low.
 have[CatType Cat]:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase[::]_ _ 27271%num 27274%num 27273%num 27272%num 27270%num 31 32 PayloadType PayloadWidth (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(303,82)27274%num _ Logic.eq_refl Logic.eq_refl) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(303,83)27273%num _ Logic.eq_refl Logic.eq_refl) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(303,84)27272%num _ Logic.eq_refl Logic.eq_refl) (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(303,85)27270%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(303,86)27268%num 27270%num 64 Logic.eq_refl Logic.eq_refl CatType)Cat Payload. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext size_low.
Qed.
End Actual.
End ReferenceCLWLoadDataShape.
