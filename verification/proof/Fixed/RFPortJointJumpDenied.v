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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointKindInverse.
From NutFixed Require Import RFPortJointGuardLink RFPortJointNoWriter RFPortJointDestinationCode
 RFPortJointSignature RFPortJointWBEncoding RFPortJointWBWidth RFPortJointDiscard RFPortJointZeroFormat.
From NutFixed Require Import RFPortJointNoDestination RFPortJointGateForward RFPortJointGuardedWriter.
From NutFixed Require Import RFPortJointGateReject RFPortJointMisa CSRPortAlignSum CSRPortAlignTargets
 CSRPortData CSRPortParity CSRPortIRQPorts.
Module RFJointJumpDenied.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointGateReject RFJointSignature.
Definition denied r u:=exists k row,
 List.In k columns /\ List.In row writes /\ RFJointGateForward.same_bits r k /\
 cell k row /\ is_zero (Store.acc (gate k) u)=false /\
 is_zero (Store.acc (RFJointGuardedWriter.control row) u)=true /\
 RFJointGuardedWriter.control row<>65116%num /\
 (RFJointGuardedWriter.control row=65265%num ->
   lsb (Store.acc 19147%num u)<>lsb (Store.acc 52564%num u)).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Lemma valid {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in
 Store.acc 20533%num s=CSRPortIRQPorts.CSRPortIRQPorts.misa_reset ->
 is_zero (Store.acc 65116%num s)=false /\
 (lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s) -> is_zero (Store.acc 65265%num s)=false).
Proof.
 move=> s Saved.
 have Enabled:extract 2 2 (Store.acc 20533%num s)=[::true] by rewrite Saved.
 split.
 - exact (negbTE (CSRPortAlignTargets.CSRPortAlignTargets.a65116 snap Enabled
     (CSRPortAlignSum.CSRPortAlignSum.jalr snap))).
 - move=> Sum. apply negbTE. apply (CSRPortAlignTargets.CSRPortAlignTargets.a65265 snap Enabled).
   by rewrite (CSRPortAlignSum.CSRPortAlignSum.n65266 snap);exact (CSRPortParity.CSRPortParity.even _ _ Sum).
Qed.
Theorem actual choices inputs result start xs states rest u w past r:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start -> samples inputs=xs++rest ->
 logged choices start xs states (u::w::past) ->
 inhibited r u -> denied r u.
Proof.
 move=> Run Init Seq Log [k [a [K [A [Link [Cell [On No]]]]]]].
 have Saved:=RFJointMisa.retained choices inputs result start xs states u w past rest Run Init Seq Log.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u. have [JR J]:=valid (RFStorage.snapshot uv) Saved.
 exists k,a. split;first exact K. split;first exact A. split;first exact Link.
 split;first exact Cell. split;first exact On. split;first exact No. split.
 - move=> Eq. rewrite Eq JR in No. discriminate.
 - move=> Eq Sum. rewrite Eq (J Sum) in No. discriminate.
Qed.
Print Assumptions actual.
End RFJointJumpDenied.
