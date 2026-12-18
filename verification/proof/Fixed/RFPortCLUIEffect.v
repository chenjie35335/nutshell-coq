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
From NutProof Require Import ImmediateExtensionSemantics DUTImmediatePayloadFormats.
From NutFixed Require Import RFPortCLUIReference.
Module RFCLUI.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module A:=RFArithmetic.
Module F:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Inductive accepts e s prev past : Prop :=
 | commit origin :
   selected e s=Some 55970%num -> wrote (index e) prev=true ->
   owner past=Some origin -> Store.acc 8279%num prev=from_nat 3 0 ->
   Store.acc 76115%num origin=from_nat 7 64 ->
   ((Store.acc 76117%num origin=zeros 64 /\
     Store.acc 76116%num origin=F.rvc_lui(Store.acc 19145%num s)) \/
    (Store.acc 76116%num origin=zeros 64 /\
     Store.acc 76117%num origin=F.rvc_lui(Store.acc 19145%num s))) ->
   accepts e s prev past.
Theorem checked : RFJoint.proved accepts.
Proof.
 move=>choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [origin Sel Hit Own Unit Op Match].
 have Data:=RFPaired.from_lane _ _ _ _ _ _ _ AluLane Log Own Unit.
 have Results:=List.Forall_inv_tail(RFALU.results _ _ _ _ _ Log).
 have Value:=RFALU.origin_result _ _ Results Own A.AddOp Logic.eq_refl Op.
 rewrite ref_select Sel local_write Hit Data. cbn [commit_port]. rewrite Value.
 rewrite (RFCLUIReference.actual_value v).
 destruct Match as [[L R]|[L R]];rewrite L R;
   first rewrite RFUpper.commute.
 all: by rewrite RFUpper.plus_zero ?(low_low _ (leqnn 64)).
Qed.
Print Assumptions checked.
End RFCLUI.
