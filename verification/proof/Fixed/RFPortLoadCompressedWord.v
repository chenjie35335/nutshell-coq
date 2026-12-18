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
Module ReferenceCLWLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 57493%num(ActualRegisterLane.lane_store view))=cat(ones 32)(zeros 32).
Proof.
 have[T27463 V27463]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 23 57497%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 57497%num(ActualRegisterLane.lane_store view))=[::false])in V27463.
 have[T27465 V27465]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 21 57499%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 57499%num(ActualRegisterLane.lane_store view))=[::true])in V27465.
 have[T27467 V27467]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 19 57501%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 57501%num(ActualRegisterLane.lane_store view))=[::false])in V27467.
 have[T27468 V27468]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 17 57502%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 57502%num(ActualRegisterLane.lane_store view))=[::false])in V27468.
 have[T27466 V27466]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 18 57500%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27466. cbn[LoFirrtl.type_of_fexpr]in V27466.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27468 in V27466.
 cbn[LoFirrtl.type_of_fexpr]in T27466. 
 have[T27464 V27464]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 20 57498%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27464. cbn[LoFirrtl.type_of_fexpr]in V27464.
 rewrite T27466 in V27464.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27467 V27466 in V27464.
 cbn[LoFirrtl.type_of_fexpr]in T27464. rewrite T27466 in T27464.
 have[T27462 V27462]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 22 57496%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27462. cbn[LoFirrtl.type_of_fexpr]in V27462.
 rewrite T27464 in V27462.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27465 V27464 in V27462.
 cbn[LoFirrtl.type_of_fexpr]in T27462. rewrite T27464 in T27462.
 have[T27276 V27276]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 24 57493%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27276. cbn[LoFirrtl.type_of_fexpr]in V27276.
 rewrite T27462 in V27276.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V27463 V27462 in V27276.
 cbn[LoFirrtl.type_of_fexpr]in T27276. rewrite T27462 in T27276.
 exact V27276.
Qed.
Theorem actual_leaf:(Store.acc 57485%num(ActualRegisterLane.lane_store view))=sext 32(low 32(RefLoadShiftMath.read_shift(Store.acc 57504%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)))).
Proof.
 have[RawType RawWidth]:=RefLoadShiftMath.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 57503%num 57504%num 2 0 (RefExtraEquations.equation view 15 57503%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 16 57495%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (RefExtraTypes.type3 view 57503%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 57495%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 57503%num(ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 57495%num(ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 57504%num(ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 25 57494%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (RefExtraTypes.type6 view 57495%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 57494%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 57495%num(ActualRegisterLane.lane_store view)))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(RefLoadShiftMath.read_shift(Store.acc 57504%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)))=64 by rewrite /RefLoadShiftMath.read_shift size_shrB RawWidth.
 change((Store.acc 57494%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(RefLoadShiftMath.read_shift(Store.acc 57504%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 26 57490%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (RefExtraTypes.type64 view 57494%num Logic.eq_refl) (RefExtraTypes.type64 view 57493%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 57490%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 57494%num(ActualRegisterLane.lane_store view))(Store.acc 57493%num(ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 57486%num 57490%num 31 0 (RefExtraEquations.equation view 27 57486%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 32 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 32 _ (cat(ones 32)(zeros 32)) Logic.eq_refl)Shift in Payload.
 have PayloadWidth:size(Store.acc 57486%num(ActualRegisterLane.lane_store view))=32 by rewrite Payload size_low.
 have[CatType Cat]:=LoadSignExtensionDirectCone.value choices phase[::]_ _ 57486%num 57489%num 57488%num 57487%num 57484%num 31 32 PayloadType PayloadWidth (RefExtraEquations.equation view 28 57489%num _ Logic.eq_refl Logic.eq_refl) (RefExtraEquations.equation view 29 57488%num _ Logic.eq_refl Logic.eq_refl) (RefExtraEquations.equation view 30 57487%num _ Logic.eq_refl Logic.eq_refl) (RefExtraEquations.equation view 31 57484%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(RefExtraEquations.reference_value view 32 57485%num 57484%num 64 Logic.eq_refl Logic.eq_refl CatType)Cat Payload. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext size_low.
Qed.
End Actual.
End ReferenceCLWLoadDataShape.
Module ReferenceCLWSPLoadDataShape.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_mask:(Store.acc 56821%num(ActualRegisterLane.lane_store view))=cat(ones 32)(zeros 32).
Proof.
 have[T28084 V28084]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 41 56825%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 56825%num(ActualRegisterLane.lane_store view))=[::false])in V28084.
 have[T28086 V28086]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 39 56827%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 56827%num(ActualRegisterLane.lane_store view))=[::true])in V28086.
 have[T28088 V28088]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 37 56829%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 56829%num(ActualRegisterLane.lane_store view))=[::false])in V28088.
 have[T28089 V28089]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 35 56830%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change((Store.acc 56830%num(ActualRegisterLane.lane_store view))=[::false])in V28089.
 have[T28087 V28087]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 36 56828%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V28087. cbn[LoFirrtl.type_of_fexpr]in V28087.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28089 in V28087.
 cbn[LoFirrtl.type_of_fexpr]in T28087. 
 have[T28085 V28085]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 38 56826%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V28085. cbn[LoFirrtl.type_of_fexpr]in V28085.
 rewrite T28087 in V28085.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28088 V28087 in V28085.
 cbn[LoFirrtl.type_of_fexpr]in T28085. rewrite T28087 in T28085.
 have[T28083 V28083]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 40 56824%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V28083. cbn[LoFirrtl.type_of_fexpr]in V28083.
 rewrite T28085 in V28083.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28086 V28085 in V28083.
 cbn[LoFirrtl.type_of_fexpr]in T28083. rewrite T28085 in T28083.
 have[T27897 V27897]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 42 56821%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V27897. cbn[LoFirrtl.type_of_fexpr]in V27897.
 rewrite T28083 in V27897.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal V28084 V28083 in V27897.
 cbn[LoFirrtl.type_of_fexpr]in T27897. rewrite T28083 in T27897.
 exact V27897.
Qed.
Theorem actual_leaf:(Store.acc 56794%num(ActualRegisterLane.lane_store view))=sext 32(low 32(RefLoadShiftMath.read_shift(Store.acc 56832%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)))).
Proof.
 have[RawType RawWidth]:=RefLoadShiftMath.actual_raw view.
 have[_ Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 56831%num 56832%num 2 0 (RefExtraEquations.equation view 33 56831%num _ Logic.eq_refl Logic.eq_refl).
 have[AmountType Amount]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 34 56823%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AmountType,Amount. rewrite (RefExtraTypes.type3 view 56831%num Logic.eq_refl) in AmountType,Amount.
 change((Store.acc 56823%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 6)(cat(zeros 3)(Store.acc 56831%num(ActualRegisterLane.lane_store view))))in Amount.
 rewrite Extract -(@low_as_extract 3 _ Logic.eq_refl) in Amount.
 have AmountValue:(Store.acc 56823%num(ActualRegisterLane.lane_store view))=cat(zeros 3)(low 3(Store.acc 56832%num(ActualRegisterLane.lane_store view))).
 { rewrite Amount. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_zeros size_low. }
 have[_ Shift]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 43 56822%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Shift. cbn[LoFirrtl.type_of_fexpr]in Shift. rewrite RawType (RefExtraTypes.type6 view 56823%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Shift.
 change((Store.acc 56822%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(shrB(to_nat(Store.acc 56823%num(ActualRegisterLane.lane_store view)))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift.
 rewrite AmountValue in Shift. have ShiftWidth:size(RefLoadShiftMath.read_shift(Store.acc 56832%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view)))=64 by rewrite /RefLoadShiftMath.read_shift size_shrB RawWidth.
 change((Store.acc 56822%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(RefLoadShiftMath.read_shift(Store.acc 56832%num(ActualRegisterLane.lane_store view))(Store.acc 53066%num(ActualRegisterLane.lane_store view))))in Shift. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ShiftWidth)in Shift.
 have[_ Masked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (RefExtraEquations.equation view 44 56799%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary in Masked. cbn[LoFirrtl.type_of_fexpr]in Masked. rewrite (RefExtraTypes.type64 view 56822%num Logic.eq_refl) (RefExtraTypes.type64 view 56821%num Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Masked.
 cbn[LoFirrtl.ebinop_op]in Masked. rewrite ?maxnn ?subnn ?zext0 in Masked.
 change((Store.acc 56799%num(ActualRegisterLane.lane_store view))=LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 56822%num(ActualRegisterLane.lane_store view))(Store.acc 56821%num(ActualRegisterLane.lane_store view))))in Masked.
 have[PayloadType Payload]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 56795%num 56799%num 31 0 (RefExtraEquations.equation view 45 56795%num _ Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 32 _ Logic.eq_refl) Masked !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ?(low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)) actual_mask in Payload.
 rewrite(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 32 _ (cat(ones 32)(zeros 32)) Logic.eq_refl)Shift in Payload.
 have PayloadWidth:size(Store.acc 56795%num(ActualRegisterLane.lane_store view))=32 by rewrite Payload size_low.
 have[CatType Cat]:=LoadSignExtensionDirectCone.value choices phase[::]_ _ 56795%num 56798%num 56797%num 56796%num 56793%num 31 32 PayloadType PayloadWidth (RefExtraEquations.equation view 46 56798%num _ Logic.eq_refl Logic.eq_refl) (RefExtraEquations.equation view 47 56797%num _ Logic.eq_refl Logic.eq_refl) (RefExtraEquations.equation view 48 56796%num _ Logic.eq_refl Logic.eq_refl) (RefExtraEquations.equation view 49 56793%num _ Logic.eq_refl Logic.eq_refl).
 rewrite(RefExtraEquations.reference_value view 50 56794%num 56793%num 64 Logic.eq_refl Logic.eq_refl CatType)Cat Payload. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_sext size_low.
Qed.
End Actual.
End ReferenceCLWSPLoadDataShape.
