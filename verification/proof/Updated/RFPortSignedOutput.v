From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
Module DividerNegationMath.
Lemma extended_negate word:
 size word= 64 ->low 64(LoFirrtl.subB_ext(zeros 1)word)=negB word.
Proof.
 move=>Width. rewrite /LoFirrtl.subB_ext size_zeros Width.
 change(low 64(subB(zext 64(zeros 1))(zext 1 word))=negB word).
 have LBound:64<=size(zext 64(zeros 1))by rewrite size_zext size_zeros.
 have RBound:64<=size(zext 1 word)by rewrite size_zext Width.
 rewrite(low_subB LBound RBound)zext_zero low_zeros.
 have Keep:low 64(zext 1 word)=word by rewrite -Width low_zext.
 by rewrite Keep -{1}Width sub0B.
Qed.
End DividerNegationMath.
Module DUTDividerQuotientSignRestoration.






Ltac member:=apply DUTDividerOutputBindings.pending;cbn[DUTDividerOutputBindings.statements List.In];tauto.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem negated_quotient:
 Store.acc 79722%num(ActualRegisterLane.lane_store view)=negB(Store.acc 79721%num(ActualRegisterLane.lane_store view)).
Proof.
 have RT:=DUTDividerOutputFacts.node_type64 view 79721%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[NT Neg]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79723%num(@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 79721%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Neg. cbn[LoFirrtl.type_of_fexpr]in NT,Neg.
 rewrite RT in NT,Neg. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Neg.
 change(Store.acc 79723%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(LoFirrtl.subB_ext(zeros 1)(Store.acc 79721%num(ActualRegisterLane.lane_store view))))in Neg.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79722%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 79723%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite NT in Tail.
 have NW:size(Store.acc 79723%num(ActualRegisterLane.lane_store view))=65 by rewrite Neg NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 79722%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 79723%num(ActualRegisterLane.lane_store view))-1)(Store.acc 79723%num(ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail NW Neg !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 apply DividerNegationMath.extended_negate.
 by rewrite(proj2(MDUDividerDatapathActual.shift_parts view))size_extract.
Qed.
Theorem selected_quotient:
 Store.acc 79716%num(ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 79706%num(ActualRegisterLane.lane_store view))then Store.acc 79721%num(ActualRegisterLane.lane_store view)
 else negB(Store.acc 79721%num(ActualRegisterLane.lane_store view)).
Proof.
 have NT:=DUTDividerOutputFacts.node_type64 view 79722%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RT:=DUTDividerOutputFacts.node_type64 view 79721%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79716%num(@Emux VarOrder.T(@Eref VarOrder.T 79706%num)(@Eref VarOrder.T 79722%num)(@Eref VarOrder.T 79721%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite NT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 negated_quotient in Value.
 have Width:size(Store.acc 79721%num(ActualRegisterLane.lane_store view))=64 by rewrite(proj2(MDUDividerDatapathActual.shift_parts view))size_extract.
 rewrite Value. case:(is_zero(Store.acc 79706%num(ActualRegisterLane.lane_store view)));apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;by rewrite ?size_negB Width.
Qed.
Theorem raw_quotient:
 low 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))=
 if is_zero(Store.acc 79706%num(ActualRegisterLane.lane_store view))then Store.acc 79721%num(ActualRegisterLane.lane_store view)
 else negB(Store.acc 79721%num(ActualRegisterLane.lane_store view)).
Proof.
 have QT:=DUTDividerOutputFacts.node_type64 view 79716%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RT:=DUTDividerOutputFacts.node_type64 view 79717%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ QValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79716%num(@Emux VarOrder.T(@Eref VarOrder.T 79706%num)(@Eref VarOrder.T 79722%num)(@Eref VarOrder.T 79721%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in QValue.
 rewrite(DUTDividerOutputFacts.node_type64 view 79722%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto))
 (DUTDividerOutputFacts.node_type64 view 79721%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto))in QValue.
 have Width:size(Store.acc 79716%num(ActualRegisterLane.lane_store view))=64 by rewrite QValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Cat]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79713%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79717%num)(@Eref VarOrder.T 79716%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat. rewrite QT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Cat.
 change(Store.acc 79713%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view)))in Cat.
 have Port:=ActualRegisterLane.lane_reference_connection view 79640%num 79713%num 128 ltac:(member)(DUTDividerOutputFacts.port_type view).
 rewrite Port Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=128))(@low_size_cat 64 _ _ Width).
 exact selected_quotient.
Qed.
End Actual.
Print Assumptions negated_quotient.
Print Assumptions selected_quotient.
Print Assumptions raw_quotient.
End DUTDividerQuotientSignRestoration.
