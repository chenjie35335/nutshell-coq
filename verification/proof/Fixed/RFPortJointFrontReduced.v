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
Module RFJointFrontReduced.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition writer_allowed u x:=
 rd u (RFJointDestinationISA.format u)<>0 -> RFJointFaultBlock.blocks u x=false.
Section Coverage.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T * seq bits)) (req:RFJoint.rule).
Definition command :=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 writer_allowed u x /\
 forall lane row,List.In lane lanes -> index lane=rd u (RFJointDestinationISA.format u) ->
    writer u=Some row -> selected lane u=Some (row_data row) -> wrote (index lane) w=true ->
    req lane u w (x::older).
Theorem reduce result : generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source ->
 command -> RFJointFrontExpanded.command choices inputs req.
Proof.
 move=> Run Along Returns Source start xs states u w x older rest Init Full Log Live Fire Own EX.
 have [Front Rule]:=Source _ _ _ _ _ _ _ _ Init Full Log Live Fire Own EX.
 split;last exact Rule.
 unfold RFJointFrontExpanded.remaining.
 case Dst:(rd u (RFJointDestinationISA.format u)==0);last exact (Front (elimF eqP Dst)).
 move=> Blocks Condition No Fetch Silent issue f pkt n owner r Origin Member Writing Match Legal Standard Z
   [Neither Prime] NZ Compact Load LoadP StackCase Alias Den.
 have Rem:=RFJointRemainder.exact_rows r Member Writing Legal Standard Z Neither Prime Compact Load LoadP StackCase Alias.
 case Group:(RFJointMoveCase.grouped r).
 - exact (RFJointMoveCase.resolve choices start xs states u w x older issue f pkt n owner r Log Live No Fetch Origin Match Group).
 have [Left _]:=RFJointClassSummary.exact_rows r u Rem Den Group.
 case:(RFJointPermittedTag.exact_rows r u Left Den)=>[Hit|[Jal|CSR]].
 - exact (RFJointReservedClass.resolve choices inputs start xs states rest u w x older issue f pkt n owner r Init Along Full Log Live No Fetch Origin Match Hit).
 - have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
   have [_ History]:=CSRPortBranchHistory.CSRPortBranchHistory.derive _ _ _ Run Returns.
   have Pair:=History _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
   rewrite U in Live Jal. have [Gate Odd]:=Jal.
   exfalso. exact (Odd (proj1 (Pair (negbT Live)) (negbT Gate))).
 - have [form [Gate Off]]:=CSR.
   have Unit:=RFJointCSRUnit.unit choices start xs states u w x older issue f pkt n owner form Log Live Fetch Origin Gate.
   have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst u. have Trap:=RFJointCSRTrap.denied (RFStorage.snapshot uv) form (negbT Live) Gate Off.
   rewrite /RFJointFaultBlock.blocks Unit eqxx Trap andTb orbT in Blocks. discriminate.
Qed.
End Coverage.
Print Assumptions reduce.
End RFJointFrontReduced.
