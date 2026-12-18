From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadFormats RFPortLoadSelect.
From NutProof Require Import ImmediatePayloadNodeSemantics DecoderMaskProjection.
From NutFixed Require Import RFPortLoadReferenceShift.
From NutFixed Require Import RFPortLoadExtraBindings.
Module ReferenceCLDLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 53737%num(ActualRegisterLane.lane_store view))=ones 64.
Proof.
 have[T24501 V24501]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 59 53741%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53741%num(ActualRegisterLane.lane_store view))=[::true])in V24501.
 have[T24503 V24503]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 57 53743%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53743%num(ActualRegisterLane.lane_store view))=[::false])in V24503.
 have[T24505 V24505]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 55 53745%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53745%num(ActualRegisterLane.lane_store view))=[::false])in V24505.
 have[T24506 V24506]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 53 53746%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53746%num(ActualRegisterLane.lane_store view))=[::false])in V24506.
 have[T24504 V24504]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 54 53744%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24504. cbn[LoFirrtl.type_of_fexpr]in V24504.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24506 in V24504.
 cbn[LoFirrtl.type_of_fexpr]in T24504. 
 have[T24502 V24502]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 56 53742%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24502. cbn[LoFirrtl.type_of_fexpr]in V24502.
 rewrite T24504 in V24502.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24505 V24504 in V24502.
 cbn[LoFirrtl.type_of_fexpr]in T24502. rewrite T24504 in T24502.
 have[T24500 V24500]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 58 53740%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24500. cbn[LoFirrtl.type_of_fexpr]in V24500.
 rewrite T24502 in V24500.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24503 V24502 in V24500.
 cbn[LoFirrtl.type_of_fexpr]in T24500. rewrite T24502 in T24500.
 have[T24313 V24313]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 60 53737%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24313. cbn[LoFirrtl.type_of_fexpr]in V24313.
 rewrite T24500 in V24313.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V24501 V24500 in V24313.
 cbn[LoFirrtl.type_of_fexpr]in T24313. rewrite T24500 in T24313.
 exact V24313.
Qed.
Theorem actual_leaf:(Store.acc 53731%num(ActualRegisterLane.lane_store view))=RefLoadShiftMath.read_shift(Store.acc 53748%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)).
Proof.
 have[RawType RawWidth]:=RefLoadShiftMath.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 53747%num 53748%num 2 0 (RefExtraEquations.equation view 51 53747%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 52 53739%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (RefExtraTypes.type3 view 53747%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 53739%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 53747%num(ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 53739%num(ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 53748%num(ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 61 53738%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (RefExtraTypes.type6 view 53739%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 53738%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 53739%num(ActualRegisterLane.lane_store view)))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(RefLoadShiftMath.read_shift(Store.acc 53748%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)))=64 by rewrite /RefLoadShiftMath.read_shift size_shrB RawWidth.
 change((Store.acc 53738%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(RefLoadShiftMath.read_shift(Store.acc 53748%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 62 53734%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (RefExtraTypes.type64 view 53738%num Logic.eq_refl) (RefExtraTypes.type64 view 53737%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 53734%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 53738%num(ActualRegisterLane.lane_store view))(Store.acc 53737%num(ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 53732%num 53734%num 63 0 (RefExtraEquations.equation view 63 53732%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 64 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 64 _ (ones 64) Logic.eq_refl)Shift in Payload.
 have[_ Alias]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 53730%num 53732%num 63 0 (RefExtraEquations.equation view 64 53730%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(RefExtraEquations.reference_value view 65 53731%num 53730%num 64 Logic.eq_refl Logic.eq_refl (RefExtraTypes.type64 view 53730%num Logic.eq_refl))Alias -(@low_as_extract 64 _ Logic.eq_refl) Payload !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). by rewrite -{1}ShiftWidth low_size.
Qed.
End Actual.
End ReferenceCLDLoadDataShape.
Module ReferenceCLDSPLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 53063%num(ActualRegisterLane.lane_store view))=ones 64.
Proof.
 have[T25073 V25073]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 74 53068%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53068%num(ActualRegisterLane.lane_store view))=[::true])in V25073.
 have[T25075 V25075]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 72 53070%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53070%num(ActualRegisterLane.lane_store view))=[::false])in V25075.
 have[T25077 V25077]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 70 53072%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53072%num(ActualRegisterLane.lane_store view))=[::false])in V25077.
 have[T25078 V25078]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 68 53073%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 53073%num(ActualRegisterLane.lane_store view))=[::false])in V25078.
 have[T25076 V25076]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 69 53071%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V25076. cbn[LoFirrtl.type_of_fexpr]in V25076.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25078 in V25076.
 cbn[LoFirrtl.type_of_fexpr]in T25076. 
 have[T25074 V25074]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 71 53069%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V25074. cbn[LoFirrtl.type_of_fexpr]in V25074.
 rewrite T25076 in V25074.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25077 V25076 in V25074.
 cbn[LoFirrtl.type_of_fexpr]in T25074. rewrite T25076 in T25074.
 have[T25072 V25072]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 73 53067%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V25072. cbn[LoFirrtl.type_of_fexpr]in V25072.
 rewrite T25074 in V25072.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25075 V25074 in V25072.
 cbn[LoFirrtl.type_of_fexpr]in T25072. rewrite T25074 in T25072.
 have[T24886 V24886]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 75 53063%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V24886. cbn[LoFirrtl.type_of_fexpr]in V24886.
 rewrite T25072 in V24886.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V25073 V25072 in V24886.
 cbn[LoFirrtl.type_of_fexpr]in T24886. rewrite T25072 in T24886.
 exact V24886.
Qed.
Theorem actual_leaf:(Store.acc 53057%num(ActualRegisterLane.lane_store view))=RefLoadShiftMath.read_shift(Store.acc 53075%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)).
Proof.
 have[RawType RawWidth]:=RefLoadShiftMath.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 53074%num 53075%num 2 0 (RefExtraEquations.equation view 66 53074%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 67 53065%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (RefExtraTypes.type3 view 53074%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 53065%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 53074%num(ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 53065%num(ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 53075%num(ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 76 53064%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (RefExtraTypes.type6 view 53065%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 53064%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 53065%num(ActualRegisterLane.lane_store view)))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(RefLoadShiftMath.read_shift(Store.acc 53075%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)))=64 by rewrite /RefLoadShiftMath.read_shift size_shrB RawWidth.
 change((Store.acc 53064%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(RefLoadShiftMath.read_shift(Store.acc 53075%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 77 53060%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (RefExtraTypes.type64 view 53064%num Logic.eq_refl) (RefExtraTypes.type64 view 53063%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 53060%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 53064%num(ActualRegisterLane.lane_store view))(Store.acc 53063%num(ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 53058%num 53060%num 63 0 (RefExtraEquations.equation view 78 53058%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 64 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 64 _ (ones 64) Logic.eq_refl)Shift in Payload.
 have[_ Alias]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 53056%num 53058%num 63 0 (RefExtraEquations.equation view 79 53056%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(RefExtraEquations.reference_value view 80 53057%num 53056%num 64 Logic.eq_refl Logic.eq_refl (RefExtraTypes.type64 view 53056%num Logic.eq_refl))Alias -(@low_as_extract 64 _ Logic.eq_refl) Payload !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). by rewrite -{1}ShiftWidth low_size.
Qed.
End Actual.
End ReferenceCLDSPLoadDataShape.
