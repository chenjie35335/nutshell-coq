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
From NutFixed Require Import RFPortJointRecognized RFPortJointZeroFetch RFPortJointThree
 RFPortJointEventEnable RFPortJointWBResult CSRPortEventClear CSRPortEventTrace
 CSRPortEventRequests CSRPortPlainWalk RFPortJointTrapFree RFPortJointTrapDrop RFPortJointFaultBlock CSRPortData.
From NutFixed Require Import RFPortJointAlternate RFPortJointKindClass RFPortJointKindInverse
 RFPortJointEnableWitness CSRPortDecoderTable.
From NutFixed Require Import RFPortJointNoDestination RFPortJointNotAtom CSRPortAtomInverse RFPortJointPrimeGuard RFPortJointZeroPage RFPortJointDiscard RFPortJointCompactZero RFPortJointGateReject.
From NutFixed Require Import RFPortJointReportClass RFPortJointReportClear RFPortJointReportPermit RFPortJointPrimeClass RFPortJointStackClass RFPortJointJumpDenied RFPortJointNotCustom RFPortJointHint.
From NutFixed Require Import RFPortJointFrontExpanded RFPortJointRemainder RFPortJointClassSummary
 RFPortJointPermittedTag RFPortJointReservedClass RFPortJointCSRUnit RFPortJointCSRTrap RFPortJointMoveCase
 CSRPortBranchHistory CSRPortModeTime CSRPortAlignHistory.
From NutFixed Require Import RFPortJointNonzeroClear RFPortJointFrontReduced.
Module RFJointFrontActual.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T * seq bits)).
Variable need : VarOrder.T -> Store.t -> Store.t -> seq Store.t -> Prop.
Definition issue:RFJoint.rule:=fun lane u w past=>
 match selected lane u,past with
 | Some out,x::older=>need out u x older
 | _,_=>False end.
Definition coverage:=
 forall start xs states u w x older rest row,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 writer u=Some row -> need (row_data row) u x older.
Theorem command:
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
   (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 coverage -> RFJointFrontReduced.command choices inputs issue.
Proof.
 move=> Raw Data start xs states u w x older rest Init Full Log Live Fire Own EX.
 split.
 - move=> NZ.
   have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
   have D:=RFObservation.append _ _ _ _ _ c states _ Tail ltac:(by rewrite !size_rcons) (view_root uv).
   have Need:=Raw _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
   rewrite X in D.
   have Checked:=Need w older D. rewrite U in NZ Live |- *.
   have [Jump _]:=proj1 Checked (negbT Live).
   exact (RFJointNonzeroClear.allowed (RFStorage.snapshot uv) x Live NZ Jump).
 - move=> lane row In Id Found Selected _.
   rewrite /issue Selected. exact (Data _ _ _ _ _ _ _ _ _ Init Full Log Live Fire Own EX Found).
Qed.
Theorem derive result:generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
    (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 coverage -> RFJointFrontExpanded.command choices inputs issue.
Proof.
 move=> Run Along Returns Events Data.
 exact (RFJointFrontReduced.reduce _ _ _ result Run Along Returns (command Events Data)).
Qed.
End Actual.
Print Assumptions derive.
End RFJointFrontActual.
