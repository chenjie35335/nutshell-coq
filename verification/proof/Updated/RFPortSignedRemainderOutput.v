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
From NutUpdated Require Import RFPortSignedOutput.
Module DUTDividerRemainderSignRestoration.






Ltac member:=apply DUTDividerOutputBindings.pending;cbn[DUTDividerOutputBindings.statements List.In];tauto.
Local Opaque TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem negated_remainder:
 Store.acc 79719%num(ActualRegisterLane.lane_store view)=negB(Store.acc 79718%num(ActualRegisterLane.lane_store view)).
Proof.
 have RT:=DUTDividerOutputFacts.node_type64 view 79718%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[NT Neg]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79720%num(@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 79718%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Neg. cbn[LoFirrtl.type_of_fexpr]in NT,Neg.
 rewrite RT in NT,Neg. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Neg.
 change(Store.acc 79720%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)(LoFirrtl.subB_ext(zeros 1)(Store.acc 79718%num(ActualRegisterLane.lane_store view))))in Neg.
 have[_ Tail]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79719%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 79720%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Tail. rewrite NT in Tail.
 have NW:size(Store.acc 79720%num(ActualRegisterLane.lane_store view))=65 by rewrite Neg NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 79719%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 79720%num(ActualRegisterLane.lane_store view))-1)(Store.acc 79720%num(ActualRegisterLane.lane_store view))))in Tail.
 rewrite Tail NW Neg !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)).
 apply DividerNegationMath.extended_negate.
 by rewrite(MDUDividerDatapathActual.remainder_slice view)size_extract.
Qed.
Theorem selected_remainder:
 Store.acc 79717%num(ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 79708%num(ActualRegisterLane.lane_store view))then Store.acc 79718%num(ActualRegisterLane.lane_store view)
 else negB(Store.acc 79718%num(ActualRegisterLane.lane_store view)).
Proof.
 have NT:=DUTDividerOutputFacts.node_type64 view 79719%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RT:=DUTDividerOutputFacts.node_type64 view 79718%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79717%num(@Emux VarOrder.T(@Eref VarOrder.T 79708%num)(@Eref VarOrder.T 79719%num)(@Eref VarOrder.T 79718%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite NT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 negated_remainder in Value.
 have Width:size(Store.acc 79718%num(ActualRegisterLane.lane_store view))=64 by rewrite(MDUDividerDatapathActual.remainder_slice view)size_extract.
 rewrite Value. case:(is_zero(Store.acc 79708%num(ActualRegisterLane.lane_store view)));apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;by rewrite ?size_negB Width.
Qed.
Theorem raw_remainder:
 extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))=
 if is_zero(Store.acc 79708%num(ActualRegisterLane.lane_store view))then Store.acc 79718%num(ActualRegisterLane.lane_store view)
 else negB(Store.acc 79718%num(ActualRegisterLane.lane_store view)).
Proof.
 have QNeg:=DUTDividerOutputFacts.node_type64 view 79722%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have QLow:=DUTDividerOutputFacts.node_type64 view 79721%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RNeg:=DUTDividerOutputFacts.node_type64 view 79719%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RLow:=DUTDividerOutputFacts.node_type64 view 79718%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ QValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79716%num(@Emux VarOrder.T(@Eref VarOrder.T 79706%num)(@Eref VarOrder.T 79722%num)(@Eref VarOrder.T 79721%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in QValue. rewrite QNeg QLow in QValue.
 have QWidth:size(Store.acc 79716%num(ActualRegisterLane.lane_store view))=64 by rewrite QValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ RValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79717%num(@Emux VarOrder.T(@Eref VarOrder.T 79708%num)(@Eref VarOrder.T 79719%num)(@Eref VarOrder.T 79718%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in RValue. rewrite RNeg RLow in RValue.
 have RWidth:size(Store.acc 79717%num(ActualRegisterLane.lane_store view))=64 by rewrite RValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have QT:=DUTDividerOutputFacts.node_type64 view 79716%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RT:=DUTDividerOutputFacts.node_type64 view 79717%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ Cat]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79713%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79717%num)(@Eref VarOrder.T 79716%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat. rewrite QT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Cat.
 change(Store.acc 79713%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view)))in Cat.
 have Port:=ActualRegisterLane.lane_reference_connection view 79640%num 79713%num 128 ltac:(member)(DUTDividerOutputFacts.port_type view).
 have CatWidth:size(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view))= 128 by rewrite size_cat QWidth RWidth.
 have Keep:low 128(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view))=Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view).
 { by rewrite -{1}CatWidth low_size. }
 change(high 64(low 128(Store.acc 79640%num(ActualRegisterLane.lane_store view)))=
 if is_zero(Store.acc 79708%num(ActualRegisterLane.lane_store view))then Store.acc 79718%num(ActualRegisterLane.lane_store view)
 else negB(Store.acc 79718%num(ActualRegisterLane.lane_store view))).
 rewrite Port Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 128))Keep(@high_size_cat 64 _ _ RWidth).
 exact selected_remainder.
Qed.
End Actual.
Print Assumptions negated_remainder.
Print Assumptions selected_remainder.
Print Assumptions raw_remainder.
End DUTDividerRemainderSignRestoration.
