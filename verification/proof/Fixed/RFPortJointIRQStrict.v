From NutFixed Require Import RFPortJointBatch RFPortJointIRQSpecialRead CSRPortLedger RFPortJointIRQReadback RFPortJointIRQExactRead RFPortJointIRQPC RFPortJointJumpBase.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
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
From NutFixed Require Import RFPortJointWindow RFPortJointPipeCone RFPortJointPipeHistory RFPortJointReady RFPortLoadHistoryFire MemoryQueueOccupancyStep.
From NutFixed Require Import RFPortJointQueueReset RFPortJointLoadPulse MemoryQueueRunHistory.
From NutFixed Require Import RFPortJointLoadLedger RFPortJointReadValid RFPortLoadHistoryBuffered RFPortLoadReference.
From NutFixed Require Import RFPortJointLoadWindow RFPortLoadHistoryRAM RFPortLoadHistoryReport MemoryDataQueueDequeue RFPortJointLoadCredit RFPortJointBalancedLoad RFPortLoadHistoryControl.
From NutFixed Require Import QueueReceiptCore.
From NutFixed Require QueueReceiptReplay.
From firrtl Require Import LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import CheckerSnapshot PCPortRegisters RFPortJointTokenIdle RFPortJointTokenRoute RFPortJointTokenQuietTypes RFPortJointPageLoadPF RFPortJointPageStorePF.
From NutFixed Require Import RFPortJointFaultRisk RFPortJointTokenExitFacts RFPortJointReadReset RFPortJointTokenMiss RFPortJointWalkBranch.
From NutFixed Require Import RFPortJointBusyOrigin RFPortJointTokenBoundary RFPortJointTokenFirst RFPortJointClearHistory RFPortJointTokenOutput RFPortJointTokenPriorFault.
From NutFixed Require Import RFPortJointWalkOwner RFPortJointFaultBack RFPortJointFaultYoung RFPortJointClearStep RFPortJointNoA LSUIdleHistory RFPortJointTokenTranslated.
From NutFixed Require Import RFPortJointWalkMark RFPortJointWalkClear RFPortJointExitRun.
From NutFixed Require Import RFPortJointWalkRegisters RFPortJointExitProtocol RFPortJointWalkFinal RFPortJointTokenHistory RFPortJointFlushLine RFPortJointClockPins RFPortJointWalkWait RFPortJointWalkSelect RFPortJointWalkHistory RFPortJointWalkPhase CSRPortIdleWiring CSRPortData.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Import ReferenceLayout.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointThree RFPortJointCSRFrame RFPortJointCSRForm CSRPortOwnedOperation CSRPortSelectedOrigin CSRPortAccessOwner CSRPortPlainWalk CSRPortTransaction.
From NutFixed Require Import CSRPortEventRequests CSRPortEventOwnership CSRPortOpcode.
From NutFixed Require Import RFPortJointWriterGrants RFPortJointExtraDenied RFPortJointCatalog RFPortJointPlainAddress RFPortJointDestination RFPortJointSignatureOne CSRPortPlainFrame CSRPortThreeView CSRPortPlainIdle CSRPortALU CSRPortEventTrace.
From NutFixed Require RFPortJointOffNodes CSRPortFetchPage.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Import ReferenceLayout.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointISACatalog RFPortJointScope RFPortLoadISAName RFPortJointDestinationISA RFPortJointTicket.
From NutFixed Require Import FixedCSRAllowed.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Import ReferenceLayout.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import CSRPortPhysical CSRPortGuardShapeHistory CSRPortGuardShapeEvidence CSRPortGuardShape CSRPortEpcEvidence CSRPortEpcHistory CSRPortBranchHistory CSRPortModeTime RFPortJointCSRBranch.
Module RFJointIRQMasked.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem actual effects choices inputs result start xs states u w x older rest :
 generated_lo_run choices inputs=Some result ->
 RFJointOtherPrior.rules choices effects inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointCycle.all_before effects (w::x::older) ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source ->
 ~ RFJointScope.remaining (Store.acc 19671%num u) -> ~ RFJointCSRBranch.pending x u.
Proof.
 move=> Run Rules Init Seq Log Prior Warm Paths Outside [Remain|[field [_ Mask]]];first exact (Outside Remain).
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Full [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have Link:=fun r Ok=>RFJointOtherPrior.live choices effects inputs result r
    start p a b (c::rest) prev s0 s1 _ Run Rules Ok Init Full Exec Ev Ew Tail Prior.
 have W0:CSRPortData.CSRPortData.active (lane_store v) 76042%num=false by rewrite -X.
 rewrite X in Mask.
 destruct field.
 - have [Path _]:=CSRPortBranchHistory.CSRPortBranchHistory.derive _ _ _ Run Paths.
   have [_ EP]:=CSRPortEpcHistory.CSRPortEpcHistory.walk _ _ Path _ _ _ _ _ _ _ _ _ _ v wv uv Init Full Exec Ev Ew Eu.
   have Even:=CSRPortEpcEvidence.CSRPortEpcEvidence.shaped v wv uv
      (Link CSRPortPhysical.CSRPortPhysical.RMepc Logic.eq_refl) Eu W0 EP.
   have E:false=true:=Logic.eq_trans (Logic.eq_sym Even) Mask. discriminate.
 - unfold ProtocolRun.initial_run in Init.
   have Source:=CSRPortGuardShapeHistory.CSRPortGuardShapeHistory.actual v wv uv _ start p Init Exec Ev Ew Eu.
   have [Clean _]:=CSRPortGuardShapeEvidence.CSRPortGuardShapeEvidence.shaped v wv uv
      (Link CSRPortPhysical.CSRPortPhysical.RMtvec Logic.eq_refl) Eu W0 Source.
   have Bit:=CSRPortGuardShape.CSRPortGuardShape.vec _ Clean.
   have E:false=true:=Logic.eq_trans (Logic.eq_sym Bit) Mask. discriminate.
Qed.
End RFJointIRQMasked.
From NutFixed Require Import RFPortJointOldState.
From NutFixed Require Import CSRPortPrefixWalk CSRPortReducedTrace CSRPortPCFuture CSRPortDecodedPlain.
Module RFJointIRQSharedLedger.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Import CSRPortModeTime.CSRPortModeTime CSRPortReducedTrace.CSRPortReducedTrace.
Definition inputs_ok choices inputs :=
 windows choices inputs pending /\
 sync_writes choices inputs /\ state_writes choices inputs.
Theorem previous choices effects inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJoint.proved effects ->
 windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices) ->
 windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source ->
 inputs_ok choices inputs ->
 RFJointOldState.anchors choices inputs effects /\
 RFJointOtherPrior.rules choices effects inputs /\
 CSRPortLedger.CSRPortLedger.controls choices effects inputs.
Proof.
 move=> Run Along Valid Origins Events Returns [Flags [Sync State]].
 have Base:CSRPortReducedTrace.CSRPortReducedTrace.source choices inputs :=
   conj Origins (conj Returns (conj Events (conj Flags (conj Sync State)))).
 split;last (have [Modes Rest]:=core _ _ _ _ Run Along Valid Base;exact (conj Rest Modes)).
 have Modes:=proj1 (core _ _ _ _ Run Along Valid Base).
 have Extra:=plain_unrestricted choices inputs.
 have Steps:=CSRPortDecodedPlain.CSRPortDecodedPlain.all_steps _ _ _ _ Run Along Valid Modes
   (offer _ _ _ _ (decoder _ _ Base) Extra).
 move=> start xs i0 i1 rest older s0 s1 stores Init Split Trace EX Mid Log Prior.
 exact (CSRPortPrefixWalk.CSRPortPrefixWalk.live_prefix choices effects inputs result start xs i0 i1 rest older s0 s1 stores
    Run Steps Init Split Trace EX Mid Log Prior).
Qed.
End RFJointIRQSharedLedger.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Import ReferenceLayout.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointDispatch RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort.
From NutFixed Require Import RFPortJointRecognized RFPortJointLoadSlot RFPortJointLoadQuiet RFPortJointLoadPolicy.
From NutFixed Require Import RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDynamic RFPortJointOperands RFPortJointImmOwner RFPortJointLoadIssue RFPortLoadHistoryOwner RFPortLoadHistoryOffset RFPortLoadEffects.
From NutFixed Require Import RFPortJointLoadPair RFPortJointLiteral RFPortJointFormatOwner RFPortJointFormat RFPortLoadHistoryLow RFPortLoadHistoryIssue RFPortJointLoads.
From NutFixed Require Import RFPortJointReadAlign RFPortJointLoadCW RFPortJointUnitCapture.
From NutFixed Require Import RFPortJointLoadDispatch.
From NutFixed Require Import RFPortJointRelease RFPortJointLoadIdle.
From NutFixed Require Import RFPortJointWaitHistory RFPortJointLoadRoute.
From NutFixed Require Import RFPortJointIdleHistory RFPortJointLoadFlight RFPortJointNarrow.
From NutFixed Require Import RFPortJointLoadTime RFPortJointLoadClock RFPortJointGrant.
From NutFixed Require Import RFPortJointLoadLocks.
From NutFixed Require Import RFPortJointReadOwner RFPortJointAllNarrow RFPortJointReadHistory.
From NutFixed Require Import RFPortJointLoadAge RFPortJointGranted.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointImmediateTags RFPortJointImmediateProof RFPortJointWide.
From NutFixed Require Import RFPortJointJumpOutput RFPortJointJumpProof RFPortJointJumpKind RFPortJointImmediateOps.
From NutFixed Require Import RFPortJointUOpProof RFPortJointUOpKind.
From NutFixed Require Import RFPortJointAlternate RFPortJointJumpLift.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Import ReferenceLayout.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointAccess RFPortJointInterior RFPortJointPairLift RFPortJointRegisterLift RFPortJointImmediateLift RFPortJointRegisterProof RFPortJointCMKind RFPortJointCSKind RFPortJointCIKind RFPortJointPairKind RFPortJointRegisterKind.
From NutFixed Require Import RFPortJointPairProof RFPortJointCIProof.
From NutFixed Require Import RFPortJointCSProof.
From NutFixed Require Import RFPortJointCMProof.
From NutFixed Require Import RFPortJointHistory RFPortJointResolvedBase RFPortJointTokenWindow.
From NutFixed Require Import RFPortJointAllLoads.
From NutFixed Require Import RFPortJointCIBase RFPortJointRegisterHistory.
Import ReferenceLayout.
From NutFixed Require Import RFPortJointMDUTiming.
From NutFixed Require Import RFPortJointFrontExpanded.
From NutFixed Require Import RFPortJointSharedApplications.
From NutFixed Require Import RFPortJointFrontActual RFPortJointSharedOwner.
From NutFixed Require Import LoadReportPipelineMath LoadReportPipelineTrace RFPortJointReadCharacter.
From NutFixed Require Import LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone LSUWaitStable LSUResponseSilent LSUResponseRegister LSUReportPhaseEquation LSUReportPhaseGuards LSUOutstandingNoDrain MemoryQueueResetProtocol CacheLSUReset.
From NutFixed Require Import ActualCommitPipeline ActualTrapCommitFlush ActualEventOrigin CSRPortPCXGate CSRPortPCWGate CSRPortCommitReady CSRPortCursorBase EventPortCommit EventPortCommitRegisters EventPortDelay EventPortRegisters EventPortSignals CSRPortTrapPulse MemoryObservation MemorySource MemoryLane X0Logic RFPortJointTrapFree.
From NutFixed Require Import RFPortJointReadMask RFPortJointReadRows RFPortJointReadSource RFPortJointLoadPartial RFPortJointLoadState RFPortJointLoadDepth RFPortJointLoadFU RFPortJointGuardLink RFPortJointReportActive RFPortJointReportClear CSRPortQueueRead CSRPortIssueRegisters CSRPortFetchPage RFPortJointReadReceipt RFPortJointWritePulse.
From NutFixed Require Import RFPortJointReadCommand RFPortJointReadPrior RFPortJointAlignFunc RFPortJointBusyHistory RFPortJointBits RFPortJointNoAGates RFPortJointLaunch ForwardNodes MemoryReportFlagCone MemoryReportFlagBits MemoryReportReadAdvance MemoryReportFlagStep LSURequestBus LSURequestCapture.
From NutFixed Require Import RFPortJointBusyStep RFPortJointBusyPair RFPortJointNoATrace.
From NutProof Require Import DecoderMaskProjection.
From NutFixed Require Import CSRPortPriority CSRPortDecoderTable CSRPortDecoderOverride CSRPortInverseOverride CSRPortAtomInverse CSRPortAtomTable CSRPortQueuePush CSRPortDecoderPaths CSRPortNoAtom CSRPortPCResident RFPortJointLoadPattern.
From NutFixed Require Import RFPortJointPCLineage.
From NutFixed Require Import RFPortJointStackGate RFPortJointReportPermit RFPortJointReportTree RFPortJointReportRows RFPortJointReportStep RFPortJointFaultBlock FixedCSRCommon.
From NutFixed Require Import RFPortJointClockLSU RFPortJointFaultFire RFPortJointFaultDrive.
From NutFixed Require Import RFPortJointPageSuppress CSRPortEventQueueRead CSRPortEventPacket CSRPortEventPacked.
From NutProof Require Import DecoderMaskMismatchProjection BooleanNodeZero OpcodeWordProjection.
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import CSRPortFrontendTypes CSRPortFrontendGate CSRPortFrontendRoute CSRPortFrontendReplay CSRPortStandard CSRPortQueueDecode DUTFrontendPipelineHistory.
From NutFixed Require Import RFPortJointPlain RFPortCSRVisible RFPortCSRDUT RFPortCSRBinding RFPortJointCSRDUT RFPortJointCSRRead RFPortJointCSRPrefix RFPortJointCSR RFPortJointCovered RFPortJointVisible RFPortJointAdditional RFPortJointIRQHistory RFPortJointSelectedAddress CSRPortPlainRead CSRPortUniform FixedCSRReadResult FixedCSRReadPorts FixedCSRRaw FixedCSRMaskValue FixedCSRConstants FixedCSRBank FixedCSRPrefixWires FixedCSRImplemented FixedCSRXLen.
Module RFJointIRQCounterApplications.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Definition requests base effects:=RFJointCounterRoute.requests base RFJointLoadIdle.load effects.
Theorem reduce base effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJointSharedOwner.owners choices inputs ->
 RFJoint.proved effects ->
 RFJointOtherPrior.rules choices effects inputs ->
 CSRPortLedger.CSRPortLedger.controls choices effects inputs ->
 RFJointIRQFootprint.historical choices inputs effects ->
 RFJointDispatch.single choices inputs (requests base effects) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded
   (RFJointOldState.requests base RFJointLoadCW.loads) effects).
Proof.
 move=> Run Along Owners Valid All Modes Needed Ledger.
 have Response:=RFJointIdleHistory.requests base RFJointCounterRoute.csr effects choices inputs Along Ledger.
 have Load:=RFJointLoadPolicy.reduce base RFJointCounterRoute.csr effects choices inputs result Run Response.
 exact (RFJointIRQFootprint.transfer choices inputs result effects Run Along Owners Valid Modes All Owners base RFJointLoadCW.loads Needed Load).
Qed.
End RFJointIRQCounterApplications.
Module RFJointIRQISAFinal.
Import RFJointISACatalog.
Definition need := RFJointCoverage.full.
Definition issue := RFJointFrontActual.issue need.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp dictionary lanes R.eval_module writes.
Theorem dispatch_expanded choices inputs result:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJointOtherPrior.rules choices RFJointJumpBase.effects inputs ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source ->
 RFJointSharedOwner.owners choices inputs ->
 RFJointAlternate.command choices inputs issue ->
 RFJointAlternate.command choices inputs
  (RFJointLoadPolicy.combined (RFJoint.union (RFJoint.union RFJointResolvedBase.pc RFJointJumpLift.dispatch) RFJointImmediateOps.rules) RFJointLoadCredit.request RFJointCounterRoute.csr RFJointJumpBase.effects).
Proof.
 move=> Run Along Rules Paths Owners Control start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Choice Cases]:=Control _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Choice.
 move=> lane row In Id Writer Select Hit Mode Earlier.
 have Front:=RFJointAlternate.ordinary _ _ _ _ In Id Choice.
 have Checked:=RFJointJumpBase.valid.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 have Candidate:=Cases lane row In Id Writer Select Hit.
 unfold issue, RFJointFrontActual.issue in Candidate. rewrite Select in Candidate.
 have Need:=Candidate NZ.
 have Complete:covered (row_data row).
 { unfold RFJointSignatureOne.writer in Writer.
   have [Present On]:=@List.find_some _ _ _ _ Writer.
   have [p [s1 [i [uv [_ [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   rewrite U in On. unfold lane_store in On.
   have [k [K [IdK G]]]:=RFJointSignatureOne.cause row Present On.
   rewrite IdK. exact (RFJointISACatalog.live (RFStorage.snapshot uv) k K G). }
 unfold covered in Complete.
 case CM:(row_data row \in RFJointCMKind.outputs) in Complete.
 - left. right. exact (RFJointCMProof.actual RFJointJumpBase.effects Checked _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit CM Earlier).
 case CS:(row_data row \in RFJointCSKind.outputs) in Complete.
 - left. right. exact (RFJointCSProof.actual RFJointJumpBase.effects Checked _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit CS Earlier).
 case CI:(row_data row \in RFJointCIKind.outputs) in Complete.
 - left. right. exact (RFJointCIProof.actual RFJointJumpBase.effects Checked _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit CI Earlier).
 case Pair:(row_data row \in RFJointPairKind.outputs) in Complete.
 - left. left. left. apply RFJointRegisterHistory.embed. right. exact (RFJointPairProof.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit Pair).
 case Reg:(row_data row \in RFJointRegisterKind.outputs) in Complete.
 - have Timing:=RFJointMDUTiming.actual _ Checked choices inputs result start xs tail states u w x older lane row Run Seq EX Earlier Init Log Valid Fire Own Front In Id Writer Select Hit Reg.
   left. left. left. apply RFJointRegisterHistory.embed. exact (RFJointRegisterProof.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit Reg Timing).
 case I:(row_data row \in RFJointImmediateTags.outputs) in Complete.
 - left. right. left. exact (RFJointImmediateProof.actual RFJointJumpBase.effects Checked _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit I Earlier).
 case J:(row_data row \in RFJointJumpKind.outputs) in Complete.
 - left. left. right. exists (row_data row). exact (conj Select (or_introl J)).
 case U:(row_data row \in RFJointUOpKind.outputs) in Complete.
 - left. left. right. exists (row_data row). exact (conj Select (or_intror U)).
 right.
 case L:(load (row_data row))=>[isa|] in Complete.
 - have Sel:selected lane u=Some (ReferenceLoads.output (RFLoadISAName.correct_reference_op isa))
     by rewrite Select (loaded _ _ L).
   have Taken:=RFJointReceiptAccess.at_checker choices inputs result start xs states u w x older tail lane
     (RFLoadISAName.correct_reference_op isa) Run Along Owners Init Seq Log Valid Fire NZ Front Sel.
   left. exists isa. exact (conj Sel (RFJointReceiptAccess.consumed _ _ _ _ _ Taken)).
 case K:(csr (row_data row))=>[k|] in Complete;last discriminate.
 have Sel:selected lane u=Some (RFJointCSRForm.output k) by rewrite Select (control _ _ K).
 have [Warm [Unit NZOp]]:=RFJointSharedOwner.recovered choices inputs result start xs states u w x older tail lane k
   Run Owners Init Seq Log In Sel Fire.
 have Legal:=RFJointCounterPorts.permit choices start xs states u w (x::older) lane k Log Sel.
 right. case:(Need k K Legal)=>[[ctr [Addr Same]]|Ordinary].
 - left.
   have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZOp.
   exact (RFJointCounterPorts.accepted choices start xs states u w x older lane k ctr
     Log Sel Hit Own Unit Aligned Mode Addr Same).
 - right. exists k,x,older. split;first reflexivity. split;first exact Sel.
   exact (RFJointIRQMasked.actual RFJointJumpBase.effects choices inputs result start xs states u w x older tail
      Run Rules Init Seq Log Earlier Warm Paths Ordinary).
Qed.
Theorem ledger choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJointIRQSharedLedger.inputs_ok choices inputs ->
 RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices) ->
 RFJointAltJumpLift.prior_at RFJointJumpBase.effects choices inputs ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
    (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source ->
 RFJointCoverage.covers choices inputs RFJointCoverage.required ->
 RFJointOldState.anchors choices inputs RFJointJumpBase.effects /\
 RFJointDispatch.single choices inputs RFJointJumpBase.requests.
Proof.
 move=> Run Along Source Reads Origins PC Events Paths Evidence.
 have Data:=RFJointCoverage.adjust choices inputs result Run Events Evidence.
 have Policy:=RFJointFrontActual.derive choices inputs need result Run Along Paths Events Data.
 have Using:=RFJointFrontExpanded.reduce choices inputs issue result Run Along Events Policy.
 have [Plain [Prior Modes]]:=RFJointIRQSharedLedger.previous _ _ _ _ Run Along RFJointJumpBase.valid Origins Events Paths Source.
 have Front:=dispatch_expanded choices inputs result Run Along Prior Paths Events Using.
 have Closed:=RFJointAltJumpLift.reduce RFJointResolvedBase.pc RFJointLoadCredit.request RFJointCounterRoute.csr
   RFJointJumpBase.effects choices inputs result Run PC Front.
 have Page:=fun start Init=>RFJointWalkFinal.page choices inputs start Init Along.
 have Response:=fun start op Init=>RFJointExitProtocol.responses choices inputs start Init Along op.
 have Credits:=RFJointAltLoadCredit.derived RFJointJumpBase.pc RFJointCounterRoute.csr RFJointJumpBase.effects
  choices inputs Along Closed.
 have Ledger:=RFJointAltBalancedLoad.reduce RFJointJumpBase.pc RFJointCounterRoute.csr RFJointJumpBase.effects
               choices inputs result Run Along RFJointJumpBase.valid Page Response Credits.
 have Route:=RFJointIRQCounterApplications.reduce RFJointJumpBase.base RFJointJumpBase.effects
               choices inputs result Run Along Events RFJointJumpBase.valid Prior Modes Reads Ledger.
 exact (conj Plain Route).
Qed.
End RFJointIRQISAFinal.
From NutFixed Require Import RFPortJointHitOrigin RFPortJointHitUnchanged RFPortJointWalkSnapshot RFPortJointWalkPaths RFPortJointFaultNoHit.
From NutFixed Require Import CSRPortIdleControl CSRPortFaultWiring CSRPortValueIntent CSRPortValuePolicy CSRPortValueRoute CSRPortValuePorts CSRPortValueMasks CSRPortWindow CSRPortActiveState CSRPortTvalCombined CSRPortTvalEvent CSRPortCandidate CSRPortDecode.
From NutFixed Require Import CSRPortValueCones CSRPortValueTrace CSRPortTrapMux CSRPortTrapLogic.
From NutProof Require Import LoEvalInputs.
From NutFixed Require Import RFPortJointAlignFault CSRPortIFUWalkGate CSRPortIFUTrapPacket CSRPortFaultSelect.
From NutFixed Require Import RFPortJointHitPins LSURequestQuiet.
From NutFixed Require Import CSRPortIFUFlags CSRPortModeNodes CSRPortModeTypes CSRPortModeRegisters CSRPortModeDriver CSRPortModeLogic CSRPortPrivilege.
From NutFixed Require Import CSRPortFaultTrigger EventPortVector EventPortSources.
From NutFixed Require Import CSRPortPCSourceEndpoint RFPortJointMode.
From NutFixed Require Import CSRPortPCDestination CSRPortReturnSource CSRPortReturnTest CSRPortAlternate CSRPortReturnBoundary CSRPortPCPulse CSRPortPCParity CSRPortPCResolved CSRPortPCAdjacency CSRPortLog RFPortJointEnableWitness RFPortJointZeroSource RFPortJointSignatureMask RFPortJointSignature RFPortJointDiscard.
From NutFixed Require Import CSRPortPCClock CSRPortPCFIFO CSRPortIFUTrapLimit CSRPortIFUTrapData CSRPortIFUFaultLSU CSRPortIFUFaultStall CSRPortIFUWalkPage CSRPortIFUWalkYoung CSRPortPCResolved77 CSRPortUnitRetire CSRPortSystemActive ActualEdgeSnapshot.
From NutFixed Require Import CSRPortAccessOrigin CSRPortEventClear.
From NutFixed Require Import CSRPortIFUTrapOwner CSRPortIFUIntrFlags CSRPortIssueCapture.
From NutFixed Require Import CSRPortTvalPrior CSRPortAlignHistory.
From NutFixed Require Import CSRPortReturnActive.
From NutFixed Require Import EventPortShared EventPortMuxLogic CSRPortFaultFold CSRPortIFUWalkBusy CSRPortPCProtocol.
From NutFixed Require Import RFPortJointWriterDefined RFPortJointZeroPath RFPortJointCSRNominal FixedCSRSelect CSRPortIFUTrapLocal CSRPortIFUTrapInvalid.
From NutFixed Require Import CSRPortIFUFaultInverse CSRPortIFUFaultInverseTable CSRPortNonzero.
From NutFixed Require Import CSRPortIFUIntrReverse.
From NutFixed Require Import RFPortJointFaultProjection RFPortJointHazardFault.
From NutFixed Require Import CSRPortIFUFaultPage CSRPortTvalDecode.
Module RFJointIRQReplayHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortReducedTrace.CSRPortReducedTrace
 EventPortVector.EventPortVector EventPortSources.EventPortSources
 CSRPortEventRequests.CSRPortEventRequests CSRPortValueInstructions.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition fields choices inputs :=
 CSRPortModeTime.CSRPortModeTime.windows choices inputs RFJointTrapPriority.required /\
 sync_writes choices inputs /\ state_writes choices inputs.
Theorem derive choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointEventStall.observed choices) ->
 fields choices inputs -> RFJointIRQSharedLedger.inputs_ok choices inputs.
Proof.
 move=> Run Along Commits [Payload Rest]. split;last exact Rest.
 have Traps:=RFJointTrapPriority.restore choices inputs Along Commits Payload.
 move=> start zs j k l tail prev s1 s2 s3 w u z Init Split Trace W U Z.
 split;last exact (Traps _ _ _ _ _ _ _ _ _ _ w u z Init Split Trace W U Z).
 clear z Z.
 case/lastP:zs w u Split Trace W U=>[|xs i] w u Split Trace W U Reset Invalid.
 - change (Some start=Some prev) in Trace. injection Trace as Root. subst prev.
   left. exact (RFJointRawPage.initial choices _ start _ _ _ w Init).
 have Cut:samples inputs=xs++i::j::k::l::tail by rewrite Split -cats1 -catA.
 have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 case:(RFJointReplayValue.decide (lane_store v))=>[Pulse|Absent].
 - have EarlierTrap:=RFPortJointBatch.RFJointReplayHistory.previous choices inputs result Run Along Commits Traps
     start xs i j k (l::tail) before prev s1 s2 v.
   rewrite -(size_rcons xs i) in EarlierTrap.
   have Slot:=EarlierTrap w u Init Cut Earlier Eval W U Pulse.
   have Stable:=proj1 (RFJointReplayValue.crossing choices inputs start Init Along
      xs (j::k::l::tail) before i prev j s1 v w Cut Earlier Eval W Pulse) Slot.
   right. exact (RFJointReplayValue.unchanged_routes _
      (RFJointReplayValue.actual choices inputs start Init Along
       xs (k::l::tail) before i prev j s1 v w Cut Earlier Trace Reset Invalid Pulse) Stable).
 left. exact (RFJointPageRepeat.missed choices inputs start Init Along xs (j::k::l::tail)
      before i prev j s1 v w Cut Earlier Trace Invalid (fun H=>False_rect _ (Absent H))).
Qed.
End RFJointIRQReplayHistory.
From NutFixed Require Import CSRPortEntryRegister CSRPortBalance CSRPortBalancedHistory CSRPortModeHistory.
Module RFJointIRQStrictTickets.
Import LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Lemma inputs_cut choices inputs small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 RFJointIRQSharedLedger.inputs_ok choices inputs -> RFJointIRQSharedLedger.inputs_ok choices small.
Proof.
 move=> Cut Init [Pending [Sync State]].
 split;first exact (PCStrictCut.windows choices inputs small rest _ Cut Init Pending).
 split;first exact (PCStrictCut.windows choices inputs small rest _ Cut Init Sync).
 exact (PCStrictCut.windows choices inputs small rest _ Cut Init State).
Qed.
Import ActualFlatEdgeView ActualRegisterLane CSRPortPCPulse.CSRPortPCPulse.
Lemma fields_cut choices inputs small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 RFJointIRQReplayHistory.fields choices inputs -> RFJointIRQReplayHistory.fields choices small.
Proof.
 move=> Cut Init [Payload [Sync State]].
 split;first exact (PCStrictCut.windows choices inputs small rest _ Cut Init Payload).
 split;first exact (PCStrictCut.windows choices inputs small rest _ Cut Init Sync).
 exact (PCStrictCut.windows choices inputs small rest _ Cut Init State).
Qed.
Lemma earlier_cut choices inputs tiny c rest :
 samples inputs=cat (samples tiny) (c::rest) ->
 (forall start,ProtocolRun.initial_run choices tiny start <-> ProtocolRun.initial_run choices inputs start) ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (RFJointEventStall.earlier choices inputs) ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices tiny (RFJointEventStall.observed choices).
Proof.
 move=> Cut Init Before start xs i j k tail prev s0 s1 s2 v w u First Split Trace EX Mid WB.
 have Ready:=PCStrictCut.windows choices inputs tiny (c::rest) _ Cut Init Before
    _ _ _ _ _ _ _ _ _ _ v w u First Split Trace EX Mid WB.
 apply Ready.
 have X:samples tiny=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Split !cat_rcons.
 have Y:size (rcons (rcons (rcons xs i) j) k)<=size (samples tiny) by rewrite X mathcomp.ssreflect.seq.size_cat leq_addr.
 apply (leq_ltn_trans Y). rewrite Cut mathcomp.ssreflect.seq.size_cat.
 change (size (samples tiny)<size (samples tiny)+(size rest).+1).
 by rewrite addnS ltnS leq_addr.
Qed.
Definition at_edge (old:RFJoint.rule) choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->
 forall small ret, generated_lo_run choices small=Some ret ->lo_assumptions_along choices small ->
 samples small=xs ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 ScopePCEntry.issued choices small ->ScopePCObservedFuture.source old choices small ->
 RFJointIRQPC.prior (lane_store v) (lane_store u) (F.Cycle (size (rcons prefix i0))) s0 s1.
Section Strict.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Regions:RFJointIRQReplayHistory.fields choices inputs.
Hypothesis EarlierEvents:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
  (RFJointEventStall.earlier choices inputs).
Lemma before_edge : at_edge RFJointJumpBase.effects choices inputs.
Proof.
 move=> start prefix final rest past older a s0 b s1 c v w u xs Init Split
    Pre EX Mid WB Log Earlier Fire small out SmallRun SmallAlong Eq First Issue Source.
 pose p:=rcons (rcons prefix a) b.
 have InitSmall:=proj2 (First start) Init.
 have SmallEnd:samples small=cat xs [::] by rewrite cats0.
 have Cut:samples small=cat p [::c] by rewrite Eq /xs /p -cats1.
 have Nonempty:p<>[::].
 { move=> Nil. have E:=f_equal (@size C.sample) Nil. by rewrite /p size_rcons in E. }
 have [tiny [ret [TinyRun [TinyAlong [TinySamples InitTiny]]]]]:=
   PCStrictCut.prefix choices small out p [::c] SmallRun SmallAlong Cut Nonempty.
 have Bridge:samples inputs=cat (samples tiny) (c::rest)
    by rewrite Split TinySamples /xs /p -cats1 -catA.
 have Boot base:ProtocolRun.initial_run choices tiny base <-> ProtocolRun.initial_run choices inputs base.
 { exact (iff_trans (InitTiny base) (First base)). }
 have Start:=proj2 (InitTiny start) InitSmall.
 have Bound:samples tiny=cat prefix [::a;b] by rewrite TinySamples /p -!cats1 -!catA.
 have Trace:=RFJointBus.execution _ _ _ _ _ Pre.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ _ _ _ A Mid (view_root w).
 have Through:=PCStrict.through_from RFJointJumpBase.effects choices small out SmallRun Source
     start p s1 _ [::c] InitSmall Cut B Earlier.
 have Limits:PCStrict.bounded choices small (size (samples tiny)).
 { rewrite TinySamples. move=> base ys i0 i1 i2 more prev t0 t1 t2 e f g Base Seq Exec X M Z Le.
   exact (Through _ _ _ _ _ _ _ _ _ _ e f g Base Seq Exec X M Z (leq_trans Le (leqnSn _))). }
 have Join:samples small=cat (samples tiny) [::c] by rewrite TinySamples.
 have Origins:=PCStrictCut.origins choices small tiny [::c] Join InitTiny Limits.
 have Live:~~is_zero (Store.acc 11610%num (lane_store u))=true by rewrite (proj1 (pulse w u)).
 have Future:=CSRPortPCFuture.CSRPortPCFuture.shift _ _ _ _ _ _ _ _ SmallEnd Log
     (or_introl (or_intror Live)).
 have Paths:=RFJointReturnHistory.paths_before choices small out SmallRun Issue Source
   start p s1 _ [::c] tiny InitSmall Cut B Earlier Future TinySamples InitTiny.
 have History:=earlier_cut choices inputs tiny c rest Bridge Boot EarlierEvents.
 have Limited:=RFJointIRQReplayHistory.derive choices tiny ret TinyRun TinyAlong History
    (fields_cut choices inputs tiny _ Bridge Boot Regions).
 have Packets:=RFJointEventStall.recover choices tiny ret TinyRun TinyAlong History Paths.
 have [Plain [Prior _]]:=RFJointIRQSharedLedger.previous choices RFJointJumpBase.effects tiny ret
   TinyRun TinyAlong RFJointJumpBase.valid Origins Packets Paths Limited.
 have [Flags [Sync State]]:=Limited.
 have Base:CSRPortReducedTrace.CSRPortReducedTrace.source choices tiny :=
   conj Origins (conj Paths (conj Packets (conj Flags (conj Sync State)))).
 have Core:=CSRPortReducedTrace.CSRPortReducedTrace.baseline choices tiny ret RFJointJumpBase.effects
    TinyRun TinyAlong RFJointJumpBase.valid Base.
 split.
 - exact (RFPortJointBatch.RFJointStrictTickets.mode_tail choices tiny ret start TinyRun Start Core prefix older a s0 b s1 c final past
      v w u Bound Trace EX Mid B Earlier Fire).
 rewrite size_rcons in Mid |- *. split.
 - exact (Plain start prefix a b [::] older s0 s1 _ Start Bound Trace EX Mid B Earlier).
 move=> r Selected. have Allowed:RFJointOtherPrior.other r by destruct r;try discriminate Selected;reflexivity. exact (RFJointOtherPrior.live choices RFJointJumpBase.effects tiny ret r start
   prefix a b [::] older s0 s1 _ TinyRun Prior Allowed Start Bound Trace EX Mid B Earlier).
Qed.
Lemma ledger : RFJointIRQPC.ledger RFJointJumpBase.effects choices inputs.
Proof.
 move=> start p final rest past prev i s0 j s1 k v w u xs Init Split Pre EX Mid WB Log Earlier _ Fire _.
 exact (before_edge start p final rest past prev i s0 j s1 k v w u Init Split Pre EX Mid WB Log Earlier Fire).
Qed.
Theorem cases_before : CSRPortPCSources.checked RFJointJumpBase.effects choices inputs.
Proof.
 have Events:=RFJointEventStall.ordered_events RFJointJumpBase.effects choices inputs result Run Along EarlierEvents.
 have LocalRoutes:=RFJointIRQPC.derive RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Events ledger Routes.
 exact (PCFromEvents.checked RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result Run Events LocalRoutes).
Qed.
End Strict.
Section Joint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Regions:RFJointIRQReplayHistory.fields choices inputs.
Hypothesis Commits:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
  (RFJointEventStall.observed choices).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:RFJointCoverage.covers choices inputs RFJointCoverage.required.
Let Cases:=cases_before choices inputs result Run Along Front Routes Regions
   (RFJointEventStall.strict _ _ Commits).
Lemma prior_cut small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 RFJointAltJumpLift.prior_at RFJointJumpBase.effects choices small.
Proof.
 move=> Cut Init start xs states u w x older tail First Split Log Earlier Live.
 have Full:samples inputs=cat xs (cat tail rest) by rewrite Cut Split -catA.
 exact (PCStrict.prior RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Cases start xs states u w (x::older) (cat tail rest)
   (proj1 (Init start) First) Full Log Earlier (or_intror (negbT Live))).
Qed.
Theorem dispatch : PCStrict.dispatch RFJointJumpBase.effects choices inputs.
Proof.
 move=> start xs states u w x older rest First Split Log Earlier _ Bound Live Fire Own EX.
 case Ret:(RFJointLastReturn.ret u).
 - exists RFJointTicket.NoneWritten. split.
   + exact (RFJointLastReturn.ticket choices inputs start xs states u w x older First Log Live Ret).
   move=> e In Id _. exact (False_ind _ (RFJointTicket.nonzero e In Id)).
 have NZ:xs<>[::].
 { have [p [prev [j [v [_ [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   move=> Empty. have Sz:=f_equal (@size C.sample) Shape.
   by rewrite Empty size_rcons in Sz. }
 have [small [ret [SmallRun [SmallAlong [Eq Init]]]]]:=
   PCStrictCut.prefix choices inputs result xs rest Run Along Split NZ.
 have Cut:samples inputs=cat (samples small) rest by rewrite Eq.
 have Limits:PCStrict.bounded choices inputs (size (samples small)) by rewrite Eq.
 have Origins:=PCStrictCut.origins choices inputs small rest Cut Init Limits.
 have Regional:=inputs_cut choices inputs small rest Cut Init
   (RFJointIRQReplayHistory.derive choices inputs result Run Along Commits Regions).
 have Paths:=RFJointReturnHistory.paths choices inputs result Run Along Front Cases
   start xs states u (w::x::older) rest small First Split Log Earlier Live Ret Eq Init.
 have [Prev Route]:=RFJointIRQISAFinal.ledger choices small ret SmallRun SmallAlong Regional
   (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ small rest Cut Init Reads) Origins (prior_cut small rest Cut Init)
   (RFJointEventStall.recover choices small ret SmallRun SmallAlong
     (PCStrictCut.windows choices inputs small rest _ Cut Init Commits) Paths)
   Paths
   (RFPortJointBatch.RFJointStrictTickets.covers_cut choices inputs small rest _ Cut Init Windows).
 have SmallFirst:=proj2 (Init start) First.
 have Whole:samples small=cat xs [::] by rewrite cats0.
 have [f [Foot Lane]]:=Route start xs states u w x older [::] SmallFirst Whole Log Live Fire Own EX.
 exists f. split;first exact Foot.
 move=> e Member Id Hit.
 have Current:RFJointActive.current RFJointJumpBase.requests e u (w::x::older).
 { move=> _ _ _ _. right. exact (Lane e Member Id Hit). }
 have Refine:=RFJointOldState.refine_old choices small RFJointJumpBase.base
   RFJointLoadCW.loads RFJointJumpBase.effects Prev.
 have [Idle|Good]:=Refine start xs states u w x older [::] SmallFirst Whole Log
   e Current Live Fire Own EX.
 - have No:=proj2 Idle. by rewrite Hit in No.
 have High:=RFJointMode.startup choices small ret SmallRun.
 rewrite Eq in High.
 have [P _]:=RFJointMode.history choices
    (head (C.zero_sample lo_module_0_ports) (samples inputs)) start xs states (u::w::x::older) First Log High.
 have Mode:=proj2 P ltac:(discriminate).
 exact (RFJointJumpBase.policy RFJointJumpBase.effects RFJointJumpBase.valid choices
    (head (C.zero_sample lo_module_0_ports) (samples inputs)) start xs states u w (x::older)
    First Log Earlier e (Good Mode Earlier)).
Qed.
Theorem joint :
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 exact (CSRPortPCSourceEndpoint.joint RFJointJumpBase.effects RFJointJumpBase.valid
   choices inputs result Run Along Front Cases dispatch).
Qed.
End Joint.
End RFJointIRQStrictTickets.
From NutFixed Require Import CSRPortRequestsPlain CSRPortRequestsState CSRPortRequestsTrap.
From NutFixed Require CSRPortIdleBoundary CSRPortEventRequirements CSRPortEventLedger CSRPortModePulse
 CSRPortDecodedState CSRPortDecodedIRQ CSRPortDecodedPlain CSRPortSeal CSRPortSealPlain CSRPortDecodedSync
 CSRPortEventOwnership CSRPortCommandWindow CSRPortPCPins CSRPortEpcHistory CSRPortBalancedHistory.
From NutFixed Require Import RFPortJointIRQOrigin RFPortJointIRQInduction RFPortJointIRQVisible
 RFPortJointSatpVisible RFPortJointMisaVisible.
From NutFixed Require Import CSRPortCommandWindow CSRPortDecodedIRQ CSRPortDecodedState CSRPortDecodedSync CSRPortEventLedger CSRPortEventRequirements CSRPortIdleBoundary CSRPortModePulse CSRPortPCEntry CSRPortPCFlush CSRPortPCObserved CSRPortPCPins CSRPortPCSourcePrefix CSRPortSeal CSRPortSealPlain MemoryLaneDecode MemoryLaneReports RFPortJointEntryHistory.
Module RFJointIRQOutcome.

Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples CSRPortModeTime.CSRPortModeTime
 CSRPortData.CSRPortData RFJointIRQStrictTickets.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes.

Section Joint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Regions:RFJointIRQReplayHistory.fields choices inputs.
Hypothesis Commits:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
  (RFJointEventStall.observed choices).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:RFJointCoverage.covers choices inputs RFJointCoverage.required.
Let Cases:=cases_before choices inputs result Run Along Front Routes Regions (RFJointEventStall.strict _ _ Commits).
Let Tickets:=dispatch choices inputs result Run Along Front Routes Regions Commits Reads Windows.
Let Frames:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Cases Tickets.
Theorem Packets:CSRPortModeTime.CSRPortModeTime.windows choices inputs
 (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Proof.
 move=> start p i j k rest prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 apply (RFJointEventStall.restore _ _ _ Run Along _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB
   (Commits _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)).
 move=> Live.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [PriorLog _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ PriorLog EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Short:samples inputs=cat (rcons (rcons p i) j) (k::rest) by rewrite Cut !cat_rcons.
 have Full:samples inputs=cat (rcons (rcons (rcons p i) j) k) rest by rewrite Cut !cat_rcons.
 have Earlier:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
    Run Along Front Cases Tickets start _ s1 _ Init B _ Short.
 have Order:=PCStrict.prior RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Cases start _ s2 _ _ _ rest Init Full D Earlier (or_intror Live).
 have Even:=PCFromEvents.even choices inputs result Run start p s2 rest past prev i s0 j s1 k v.
 rewrite !size_rcons in Even.
 have Parity:=Even w u Init Full PriorLog EX Mid WB D Order Live.
 exact (CSRPortAlignHistory.CSRPortAlignHistory.actual _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB
    (PCFallThrough.matched u Live Parity)).
Qed.
Theorem assertion10:
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (RFJointEventValid.assertion10 choices inputs result Run Packets). Qed.
Lemma prior_controls:CSRPortSeal.CSRPortSeal.history RFJointJumpBase.effects choices inputs result.
Proof.
 exists RFJointJumpBase.effects. split.
 - move=> rule Valid c init first xs final z w past I Log Previous e H. exact H.
 move=> stores [start [Init Log]] e Member.
 have Prefix:=Frames start _ _ _ Init Log [::] (Logic.eq_sym (cats0 _)).
 have All:=Prefix e Member.
 destruct stores as [|u past];first exact Logic.I.
 exact (RFJointCSRFinal.strict _ _ _ (proj1 All)).
Qed.

Lemma parity:
 windows choices inputs CSRPortEpcHistory.CSRPortEpcHistory.required /\
 windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.matched.
Proof.
 have Low:windows choices inputs (fun _ _ _ _ _ _ y=>
   active y 11610%num=true ->lsb (Store.acc 19147%num y)=false).
 { move=> start p i j k rest prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live.
   have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
   have [past [PriorLog _]]:=RFObservation.from_history _ _ _ _ _ Hist.
   have A:=RFObservation.append _ _ _ _ _ _ _ _ PriorLog EX (view_root v).
   have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
   have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
   have Short:samples inputs=cat (rcons (rcons p i) j) (k::rest) by rewrite Cut !cat_rcons.
   have Full:samples inputs=cat (rcons (rcons (rcons p i) j) k) rest by rewrite Cut !cat_rcons.
   have Earlier:=Frames start _ s1 _ Init B _ Short.
   have Order:=PCStrict.prior RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
     Run Along Front Cases start _ s2 _ _ _ rest Init Full D Earlier (or_intror Live).
   have Even:=PCFromEvents.even choices inputs result Run start p s2 rest past prev i s0 j s1 k v.
   rewrite !size_rcons in Even.
   exact (Even w u Init Full PriorLog EX Mid WB D Order Live). }
 split;move=> start p i j k rest prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live;
   have Bit:=Low _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Live.
 - move=> _ _ _. by case:(Store.acc 19147%num (lane_store u)) Bit.
 exact (PCFallThrough.matched u Live Bit).
Qed.


Let Decode:=CSRPortEventOwnership.CSRPortEventOwnership.derive _ _ Packets.
Let Valid:=RFJointJumpBase.valid.
Lemma timed:CSRPortBalancedHistory.CSRPortBalancedHistory.baseline choices RFJointJumpBase.effects inputs.
Proof.
 have Origin:=PCStrict.origins RFJointJumpBase.effects Valid choices inputs result
    Run Along Front Cases Tickets.
 have [Issues [Syn Sta]]:=RFJointIRQReplayHistory.derive _ _ _ Run Along Commits Regions.
 have Issued:=CSRPortCommandWindow.CSRPortCommandWindow.derive _ _ Packets.
 have Cmd:windows choices inputs CSRPortIdleBoundary.CSRPortIdleBoundary.instruction.
 { move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Warm Live Low _.
   exact (Issued _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live Low). }
 have Aligned:=CSRPortEventRequests.CSRPortEventRequests.derive _ _ Packets.
 have [Events Branch]:=parity.
 have Inputs:CSRPortPCPins.CSRPortPCPins.source choices inputs.
 { split;first exact Origin.
   move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   have Align:=Aligned _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
   have [Idle Rest]:=Issues _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
   split;first exact Align. split;first exact Idle. split;last exact Rest.
   move=> Live Ignored.
   exact (Branch _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live). }
 have Pins:=CSRPortPCPins.CSRPortPCPins.checked _ _ Along Inputs.
 have [Mode Raw]:=CSRPortIdleBoundary.CSRPortIdleBoundary.checked choices inputs Cmd Pins.
 have Pulse:=CSRPortModePulse.CSRPortModePulse.controls _ _ _ Run Mode.
 have Effects:=CSRPortEventLedger.CSRPortEventLedger.derive _ _ _ Run Pulse (CSRPortEventRequirements.CSRPortEventRequirements.checked _ _ _ Run Raw).
 have Sync:=CSRPortDecodedSync.CSRPortDecodedSync.gather _ _ _ _ Run Along Valid (conj Events (CSRPortReducedTrace.CSRPortReducedTrace.offer _ _ _ _ Decode Syn)).
 have State:=CSRPortDecodedState.CSRPortDecodedState.gather _ _ _ _ Run Along Valid (CSRPortReducedTrace.CSRPortReducedTrace.offer _ _ _ _ Decode Sta).
 split;first exact Pulse.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Pair Prev.
 have [T S0]:=Effects _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Pair Prev.
 split.
 - exact (Sync _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short (proj1 Pair) Prev T).
 exact (State _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short (proj2 Pair) Prev S0).
Qed.

Let Cover:=CSRPortBalancedHistory.CSRPortBalancedHistory.close _ _ _ _ Run timed.
Lemma ordinary:CSRPortSealPlain.CSRPortSealPlain.joint_history choices inputs result.
Proof.
 exists RFJointJumpBase.effects. split;first exact Valid. split;first exact prior_controls.
 have Extra:=CSRPortReducedTrace.CSRPortReducedTrace.plain_unrestricted choices inputs.
 exact (CSRPortDecodedPlain.CSRPortDecodedPlain.all_steps _ _ _ _ Run Along Valid (proj1 Cover)
   (CSRPortReducedTrace.CSRPortReducedTrace.offer _ _ _ _ Decode Extra)).
Qed.
Definition outputs:=
 RFJointSatpLedger.scope choices inputs result /\
 RFJointMisaLedger.scope choices inputs result /\
 forall b sup,RFJointIRQInduction.on_check b sup choices inputs result (RFJointIRQInduction.outside b).
Lemma residuals b sup:
 CheckerRows.CheckerRows.property (RFJointIRQLedger.line b sup) choices (R.observation_phase inputs) (C.final_state result)
 <-> RFJointIRQInduction.on_check b sup choices inputs result (RFJointIRQInduction.outside b).
Proof.
 exact (RFJointIRQClosure.common_reduction choices inputs result RFJointJumpBase.effects Run Along Packets
   (CSRPortSeal.CSRPortSeal.shorter _ _ _ _ Run Valid prior_controls) (proj1 Cover) Valid b sup).
Qed.
Definition registers:=RFJointCSRFinal.registers choices inputs result.
Theorem thirty:outputs ->registers.
Proof.
 have Relaxed:=CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along ordinary.
 have Addr:=CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along ordinary.
 have Config:=CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along ordinary.
 have Trap:=CSRPortSeal.CSRPortSeal.readyTrap _ _ _ _ Run Valid prior_controls (proj1 (proj2 Cover)).
 have Guard:=CSRPortSeal.CSRPortSeal.readyGuard _ _ _ _ Run Valid prior_controls (proj1 (proj2 Cover)).
 have Status:=CSRPortSeal.CSRPortSeal.readyStatus _ _ _ _ Run Valid prior_controls (proj2 (proj2 Cover)).
 have Value:=CSRPortSeal.CSRPortSeal.readyValue _ _ _ _ Run Valid prior_controls (proj2 (proj2 Cover)).
 move=> [Satp [Misa Ends]].
 unfold registers, RFJointCSRFinal.registers.
 split;first exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_76_11_requests choices inputs result Run Along Addr).
 split;first exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_75_12_requests choices inputs result Run Along Addr).
 split;first exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_74_13_requests choices inputs result Run Along Addr).
 split;first exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_73_14_requests choices inputs result Run Along Addr).
 split;first exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_72_15_requests choices inputs result Run Along Config).
 split;first exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_71_16_requests choices inputs result Run Along Config).
 split;first exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_70_17_requests choices inputs result Run Along Relaxed).
 split;first exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_69_18_requests choices inputs result Run Along Relaxed).
 split;first exact (proj2 (RFJointSatpLedger.run_iff _ _ _ Run) Satp).
 split;first exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_67_20_requests choices inputs result Run Along Relaxed).
 split;first exact (proj2 (residuals true true) (Ends true true)).
 split;first exact (proj2 (residuals false true) (Ends false true)).
 split;first exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_64_23_requests choices inputs result Run Along Status).
 split;first exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_63_24_requests choices inputs result Run Along Value).
 split;first exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_62_25_requests choices inputs result Run Along Trap).
 split;first exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_61_26_requests choices inputs result Run Along Config).
 split;first exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_60_27_requests choices inputs result Run Along Trap).
 split;first exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_59_28_requests choices inputs result Run Along Config).
 split;first exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_58_29_requests choices inputs result Run Along Guard).
 split;first exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_57_30_requests choices inputs result Run Along Guard).
 split;first exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_56_31_requests choices inputs result Run Along Value).
 split;first exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_55_32_requests choices inputs result Run Along Trap).
 split;first exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_54_33_requests choices inputs result Run Along Guard).
 split;first exact (proj2 (residuals false false) (Ends false false)).
 split;first exact (proj2 (residuals true false) (Ends true false)).
 split;first exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_51_36_requests choices inputs result Run Along Trap).
 split;first exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_50_37_requests choices inputs result Run Along Guard).
 split;first exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_49_38_requests choices inputs result Run Along Relaxed).
 split;first exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_48_39_requests choices inputs result Run Along Status).
 exact (proj2 (RFJointMisaLedger.run_iff _ _ _ Run) Misa).
Qed.
Theorem exact_registers: registers <-> outputs.
Proof.
 split;last exact thirty.
 unfold registers, RFJointCSRFinal.registers. move=> [R11 [R12 [R13 [R14 [R15 [R16 [R17 [R18 [R19 [R20 [R21 [R22 [R23 [R24 [R25 [R26 [R27 [R28 [R29 [R30 [R31 [R32 [R33 [R34 [R35 [R36 [R37 [R38 [R39 R44]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 split;first exact (proj1 (RFJointSatpLedger.run_iff _ _ _ Run) R19).
 split;first exact (proj1 (RFJointMisaLedger.run_iff _ _ _ Run) R44).
 move=> b sup. destruct b,sup.
 - exact (proj1 (residuals true true) R21).
 - exact (proj1 (residuals true false) R35).
 - exact (proj1 (residuals false true) R22).
 exact (proj1 (residuals false false) R34).
Qed.
End Joint.
End RFJointIRQOutcome.

Module RFJointIRQWindow.

Import LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCPulse.CSRPortPCPulse CSRPortData.CSRPortData CSRPortEventTrace.CSRPortEventTrace
 CSRPortEventPacked.CSRPortEventPacked CSRPortReturnActive.CSRPortReturnActive
 RFJointPrivilegeWindow RFJointIRQStrictTickets RFJointEventStall RFJointService.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Definition fields choices inputs :=
 CSRPortModeTime.CSRPortModeTime.windows choices inputs RFJointMemoryCause.required /\
 CSRPortReducedTrace.CSRPortReducedTrace.sync_writes choices inputs /\
 CSRPortReducedTrace.CSRPortReducedTrace.state_writes choices inputs.
Theorem regions choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 fields choices inputs ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (request choices) ->
 RFJointIRQReplayHistory.fields choices inputs.
Proof.
 move=> Run Along [Region Writes] Requests. split;last exact Writes.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have [Raw Return]:=Region _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 split;last exact Return.
 move=> Live Trap.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have [[_ [_ [_ Need]]] Addr]:=Requests _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB
    (lane_store w) past D Live.
 have Signals:=proj2 (RFJointDataConditions.actual (RFStorage.snapshot u) (lane_store v) past Live) Need.
 have Early:=proj2 (RFJointMemoryPhase.window choices inputs start xs i j k tail prev s0 s1 s2 past
    v w u Init Along Cut Old Live) Signals.
 have Memory:=RFJointLatePacket.restore choices inputs start xs i j k tail prev s0 s1 s2 past v w u
   Init Along Cut Old Live Early.
 have Match:=RFJointEventStall.memory choices inputs start xs i j k tail prev s0 s1 s2 past
   v w u Init Along Cut Old Live Memory.
 have Gate:active (lane_store v) 76015%num=CSRPortEventPacket.CSRPortEventPacket.value
     CSRPortEventQueueRead.CSRPortEventQueueRead.Flag15 (origin past):=
    CSRPortEventPacket.CSRPortEventPacket.actual _ _ _ _ _ _ Init Old _ _ _ v
      CSRPortEventBanks.CSRPortEventBanks.F76015.
 have Quiet:=RFJointIPFWires.visible choices inputs result Run start xs i j k tail prev s0 s1 s2 past
    v w u Init Cut Old EX Live.
 have Fetch:active (lane_store v) 76015%num=false:=Logic.eq_trans Gate Quiet.
 have [_ Valid]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have On:active (lane_store v) 75994%num=true by rewrite /active Valid.
 have Separate:=RFJointTrapPriority.separate choices inputs start xs prev i s0 past (j::k::tail)
   v Init Along Cut Old On.
 exact (proj1 (RFJointMemoryCause.policy (RFStorage.snapshot v) (RFStorage.snapshot u)
    Live Fetch Match Separate) (proj1 (RFJointFaultAddress.normal_form (RFStorage.snapshot v)
      (RFStorage.snapshot u) _ Live Match Addr) (Raw Live Trap))).
Qed.



Section Last.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Regions:RFJointIRQReplayHistory.fields choices inputs.
Hypothesis EarlierEvents:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
  (RFJointEventStall.earlier choices inputs).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:RFJointCoverage.covers choices inputs RFJointCoverage.required.
Lemma last_mode start prefix prev a s0 b s1 c final past
 (v:edge_view choices (F.Cycle (size prefix)) prev a s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix a))) s0 b s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix a) b))) s1 c final) :
 let p:=rcons (rcons prefix a) b in
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=rcons p c ->
 RFObservation.logged choices start prefix prev past ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] prev a false=Some s0 ->
 R.eval_module choices (F.Cycle (size (rcons prefix a))) 1 [::lo_module_0] 0%num [::] s0 b false=Some s1 ->
 R.eval_module choices (F.Cycle (size p)) 1 [::lo_module_0] 0%num [::] s1 c false=Some final ->
 active (lane_store u) 11610%num=true ->
 Store.acc 76658%num (lane_store v)=Store.acc 19164%num (lane_store u).
Proof.
 move=> p Init Split Pre EX Mid WB Live.
 have Cut:samples inputs=cat p [::c] by rewrite Split -cats1.
 have Nonempty:p<>[::].
 { move=> Nil. have Eq:=f_equal (@size C.sample) Nil. by rewrite /p size_rcons in Eq. }
 have [tiny [ret [TinyRun [TinyAlong [TinySamples First]]]]]:=
   PCStrictCut.prefix choices inputs result p [::c] Run Along Cut Nonempty.
 have Joined:samples inputs=cat (samples tiny) [::c] by rewrite TinySamples.
 have Head:=front_cut _ _ _ _ Joined First Front.
 have LocalRoutes:=routes_cut _ _ _ _ _ Joined First Routes.
 have Fields:=fields_cut _ _ _ _ Joined First Regions.
 have All:=earlier_cut choices inputs tiny c [::] Joined First EarlierEvents.
 have Counter:=RFPortJointBatch.RFJointStrictTickets.covers_cut _ _ _ _ _ Joined First Windows.
 have Cases:=cases_before choices tiny ret TinyRun TinyAlong Head LocalRoutes Fields
   (RFJointEventStall.strict _ _ All).
 have Tickets:=dispatch choices tiny ret TinyRun TinyAlong Head LocalRoutes Fields All (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ tiny _ Joined First Reads) Counter.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ _ _ _ A Mid (view_root w).
 have Full:=RFObservation.append _ _ _ _ _ _ _ _ B WB (view_root u).
 have EndTiny:samples tiny=cat p [::] by rewrite cats0.
 have Earlier:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices tiny ret
   TinyRun TinyAlong Head Cases Tickets start p s1 _ (proj2 (First start) Init) B [::] EndTiny.
 have Current:=cases_before choices inputs result Run Along Front Routes Regions EarlierEvents.
 have Source:=PCStrict.step RFJointJumpBase.effects RFJointJumpBase.valid choices inputs result
   Run Along Front Current.
 have Traps:=CSRPortIFUFuture.CSRPortIFUActual.traps choices inputs Along.
 have Fragments:=ScopeIFUConflicts.derive choices inputs result Run Traps Front.
 have Issue:=ScopeIFUSuccessor.issue choices inputs result Run Traps Fragments.
 have Fire:fires (lane_store w)=true by rewrite -(proj1 (pulse w u)).
 have EndFull:samples inputs=cat (rcons p c) [::] by rewrite cats0.
 exact (proj1 (before_edge choices inputs Regions EarlierEvents
   start prefix final [::] past prev a s0 b s1 c v w u Init EndFull Pre EX Mid WB Full Earlier Fire
   inputs result Run Along Split (fun _=>iff_refl _) Issue Source)).
Qed.
End Last.
Section Trajectory.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Regions:RFJointIRQReplayHistory.fields choices inputs.
Hypothesis Requests:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (request choices).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:RFJointCoverage.covers choices inputs RFJointCoverage.required.
Definition bounded n :=
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
   (fun start p a b c x y=>size p<=n -> observed choices start p a b c x y).
Lemma restricted n small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 size (samples small)<=n.+1 -> bounded n ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices small (RFJointEventStall.earlier choices small).
Proof.
 move=> Cut First Length Steps start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Short.
 have Bound:=leq_trans Short Length.
 exact (PCStrictCut.windows choices inputs small rest _ Cut First Steps
   start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Bound).
Qed.

Lemma current_frame n start xs i j k tail prev s0 s1 s2 q past
 (v:edge_view choices (F.Cycle (size xs)) prev i s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 j s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 k s2) :
 bounded n ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i::j::k::tail) ->
 ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev i false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 j false=Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] 0%num [::] s1 k false=Some s2 ->
 size (rcons (rcons (rcons xs i) j) k)<=n.+1 ->
 RFObservation.logged choices start (rcons (rcons (rcons xs i) j) k) s2
   (lane_store u::q::lane_store v::past) ->
 active (lane_store u) 11610%num=true ->
 RFObservation.logged choices start xs prev past /\ Store.acc 76658%num (lane_store v)=Store.acc 19164%num (lane_store u).
Proof.
 move=> IH Init Seq Trace EX Mid WB Bound History Live.
 split.
 {
   have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
   have [older [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
   have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
   have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
   have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
   have Eq0:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ History D.
   have Same:past=older:=f_equal (fun h:seq Store.t=>behead (behead (behead h))) Eq0.
   subst past.
   exact Old. }
 pose prefix:=rcons (rcons (rcons xs i) j) k.
 have Split:samples inputs=cat prefix tail by rewrite Seq /prefix !cat_rcons.
 have Nonempty:prefix<>[::].
 { move=> Nil. have Eq:=f_equal (@size C.sample) Nil. by rewrite /prefix size_rcons in Eq. }
 have [small [out [SmallRun [SmallAlong [Eq First]]]]]:=
   PCStrictCut.prefix choices inputs result prefix tail Run Along Split Nonempty.
 have Cut:samples inputs=cat (samples small) tail by rewrite Eq.
 have Earlier:=restricted n small tail Cut First ltac:(by rewrite Eq) IH.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [older [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have Mode:=last_mode choices small out SmallRun SmallAlong
    (front_cut _ _ _ _ Cut First Front) (routes_cut _ _ _ _ _ Cut First Routes)
    (fields_cut _ _ _ _ Cut First Regions) Earlier (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ small _ Cut First Reads) (RFPortJointBatch.RFJointStrictTickets.covers_cut _ _ _ _ _ Cut First Windows)
    start xs prev i s0 j s1 k s2 older v.
 cbv zeta in Mode. rewrite !size_rcons in Mode.
 exact (Mode w u (proj2 (First start) Init) Eq Old EX Mid WB Live).
Qed.
Lemma relax :
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (observed choices) ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (plain_request choices).
Proof.
 move=> Old start xs a b c rest prev s0 s1 s2 v w u Init Cut Trace EX Mid WB y past Log Live.
 have [A [I [K Rest]]]:=Old _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB y past Log Live.
 pose m:=size (rcons (rcons (rcons xs a) b) c).
 have Base:bounded m.
 { move=> start0 xs0 i0 j0 k0 end0 prev0 t0 t1 t2 v0 w0 u0 Init0 Seq0 Trace0 EX0 Mid0 WB0 _.
   exact (Old _ _ _ _ _ _ _ _ _ _ v0 w0 u0 Init0 Seq0 Trace0 EX0 Mid0 WB0). }
 have [Past Mode]:=current_frame m start xs a b c rest prev s0 s1 s2 y past v w u
     Base Init Cut Trace EX Mid WB (leqnSn m) Log Live.
 have Refined:=proj1 (csr_window choices inputs result start xs a b c rest prev s0 s1 s2 past y
     v w u Run Along Init Cut Trace Past EX WB Log Live A (proj1 Rest) Mode) I.
 have Phase:=RFJointMemoryPhase.window choices inputs start xs a b c rest prev s0 s1 s2 past v w u
    Init Along Cut Past Live.
 have Tag:=RFJointIPFWires.visible choices inputs result Run start xs a b c rest prev s0 s1 s2 past
    v w u Init Cut Past EX Live.
 have Fetch:=proj1 (RFJointIPFWires.boundary choices (lane_store v) (origin past)
    (RFStorage.snapshot u) Live Tag) (proj1 Rest).
 split.
 - move=> Reserved. have [Quiet PC]:=A Reserved.
   exact (conj (proj1 (RFJointIRQSource.packet _ _ _ _ _ Past) Quiet) PC).
 have Physical:=proj1 (RFJointFetchCondition.iff_success (RFStorage.snapshot u)) Fetch.
 have Signals:=proj1 (RFJointDataConditions.actual (RFStorage.snapshot u) (lane_store v) past Live)
    (proj1 Phase (fun Data _=>proj2 Rest Data)).
 exact (conj Refined (conj Physical Signals)).

Qed.
Lemma induction_step n:bounded n.
Proof.
 induction n as [|n IH].
 - move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
   by rewrite !size_rcons.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Bound q past History Live.
 have [[Blocked [Access Rest]] _]:=Requests _ _ _ _ _ _ _ _ _ _ v w u
     Init Seq Trace EX Mid WB q past History Live.

 have [PastLog Mode]:=current_frame n start xs i j k tail prev s0 s1 s2 q past v w u
    IH Init Seq Trace EX Mid WB Bound History Live.
 have Frontier:RFJointEventOverride.reserved (lane_store v) ->
     silent (origin past) /\ RFJointAccessPC.allowed (origin past).
 { move=> Reserved. have [Gate PC]:=Blocked Reserved.
   exact (conj (proj2 (RFJointIRQSource.packet _ _ _ _ _ PastLog) Gate) PC). }
 have Tag:=RFJointIPFWires.visible choices inputs result Run start xs i j k tail prev s0 s1 s2 past
    v w u Init Seq PastLog EX Live.
 have FetchOn:active (lane_store u) 75730%num=true:=
   proj2 (RFJointFetchCondition.iff_success (RFStorage.snapshot u)) (proj1 Rest).
 have Boundary:=proj2 (RFJointIPFWires.boundary choices (lane_store v) (origin past)
    (RFStorage.snapshot u) Live Tag) FetchOn.
 have Illegal:=proj2 (csr_window choices inputs result start xs i j k tail prev s0 s1 s2 past q
    v w u Run Along Init Seq Trace PastLog EX WB History Live Frontier Boundary Mode) Access.
 have Mem:=RFJointLatePacket.restore choices inputs start xs i j k tail prev s0 s1 s2 past v w u
   Init Along Seq PastLog Live
   (proj2 (RFJointMemoryPhase.window choices inputs start xs i j k tail prev s0 s1 s2 past v w u
      Init Along Seq PastLog Live)
      (proj2 (RFJointDataConditions.actual (RFStorage.snapshot u) (lane_store v) past Live) (proj2 Rest))).
 refine (conj Frontier (conj Illegal (conj _ (conj Boundary Mem)))).
 have Missing:exceptional (lane_store v) (lane_store u) (origin past)=false ->
    service (lane_store v) (lane_store u).
 { move=> Off. apply (from_instruction choices inputs start xs i j k prev s0 s1 s2 past q v w u
     Init Trace EX Mid WB History Live Frontier Boundary).
   by rewrite Off. }
 split.
 - case Edge:(exceptional (lane_store v) (lane_store u) (origin past)).
   + apply (proj2 (collision _ _ _ Edge (right_word v))).
     have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
     { have Packet:silent (origin past) /\ CSRPortEventPacket.CSRPortEventPacket.value CSRPortEventQueueRead.CSRPortEventQueueRead.Flag26 (origin past)=false /\ CSRPortEventPacket.CSRPortEventPacket.value CSRPortEventQueueRead.CSRPortEventQueueRead.Flag15 (origin past)=false.
       { case:(RFJointEventOverride.classify _ _ _ _ _ _ Init PastLog _ _ _ v)=>[Forced|Done];last exact Done.
         have [Quiet PC]:=Frontier Forced.
         exact (conj Quiet (conj (proj1 (RFJointAccessPC.boundary _ _ _ _ _ PastLog) PC) Tag)). }
       move:Packet. case:(origin past)=>[[pkt p]|];last exact (fun _=>Logic.I).
       move=> [Quiet Rest0]. split;first by rewrite Quiet.
       exact Rest0. }
     have [Ready _]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Live.
     have /andP [/andP [_ Fault] _]:=Edge.
     rewrite (CSRPortFetchPage.CSRPortFetchPage.actual (RFStorage.snapshot u)) Live FetchOn in Fault.
     have A:=RFObservation.append _ _ _ _ _ _ _ _ PastLog EX (view_root v).
     apply RFJointShortEven.address.
     refine (RFJointForcedArrival.even _ _ _ _ _ _ _ _ _ v Init PastLog A Ready _ Clear).
     rewrite Tag. exact Fault.
   have Good:=Missing Edge.
   case H:(hit (lane_store v) (lane_store u));first exact (proj1 (Good H)).
   rewrite /hit in H.
   move:H. case:(selects (lane_store v) 1 0);case:(selects (lane_store v) 1 1);
    case:(active (lane_store u) 59887%num);case:(breaks (lane_store u));by [].
 move=> Quiet. unfold CSRPortEventRequests.CSRPortEventRequests.high_quiet in Quiet.
 have [NoIll NoPage]:=proj1 (Bool.orb_false_iff _ _) Quiet.
 have Off:exceptional (lane_store v) (lane_store u) (origin past)=false.
 { unfold exceptional.
   case Br:(breaks (lane_store u));first by rewrite /= andbF.
   have Break:=proj1 (RFJointService.reference (RFStorage.snapshot u) Live).
   have Match:=RFJointIllegalOrigin.restore _ _ _ _ _ _ Init PastLog _ _ _ v _ _ _ _ u EX Illegal
      (conj (Logic.eq_trans Break Br) NoPage).
   rewrite NoIll in Match.
   have Clear:=proj2 (proj1 (Bool.orb_false_iff _ _) Match).
   by rewrite Clear NoPage andbF. }
 exact (same_mode _ _ Mode (Missing Off)).
Qed.
Theorem events:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (observed choices).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
 exact (induction_step (size (rcons (rcons (rcons xs i) j) k)) start xs i j k tail prev s0 s1 s2
   v w u Init Seq Trace EX Mid WB (leqnn _)).
Qed.

End Trajectory.
Lemma memory_fields_cut choices inputs small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 fields choices inputs -> fields choices small.
Proof.
 move=> Cut Init [Payload [Sync State]].
 split;first exact (PCStrictCut.windows choices inputs small rest _ Cut Init Payload).
 split;first exact (PCStrictCut.windows choices inputs small rest _ Cut Init Sync).
 exact (PCStrictCut.windows choices inputs small rest _ Cut Init State).
Qed.
Section EarlierReads.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields:fields choices inputs.
Hypothesis Requests:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (prior_request choices).
Hypothesis Reads:RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Hypothesis Windows:RFJointCoverage.covers choices inputs RFJointCoverage.required.
Definition limited n := CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
 (fun start p a b c x y=>size p<=n -> request choices start p a b c x y).
Lemma limit_cut n tiny rest :
 samples inputs=cat (samples tiny) rest ->
 (forall start,ProtocolRun.initial_run choices tiny start <-> ProtocolRun.initial_run choices inputs start) ->
 size (samples tiny)<=n -> limited n ->
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices tiny (request choices).
Proof.
 move=> Cut First Length IH start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
 have Bound:size (rcons (rcons (rcons xs i) j) k)<=size (samples tiny).
 { by rewrite Seq mathcomp.ssreflect.seq.size_cat !size_rcons -addn3 leq_add2l. }
 exact (PCStrictCut.windows choices inputs tiny rest _ Cut First IH
   start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB (leq_trans Bound Length)).
Qed.
Lemma all_short n:limited n.
Proof.
 induction n as [|n IH].
 - move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
   by rewrite !size_rcons.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB Bound q past Log Live.
 have [Blocked [Legal [Fetch Data]]]:=Requests _ _ _ _ _ _ _ _ _ _ v w u
    Init Seq Trace EX Mid WB q past Log Live.
 pose p:=rcons (rcons xs i) j.
 have Split:samples inputs=cat p (k::tail) by rewrite Seq /p !cat_rcons.
 have Nonempty:p<>[::].
 { move=> Nil. have E:=f_equal (@size C.sample) Nil. by rewrite /p size_rcons in E. }
 have [tiny [ret [TinyRun [TinyAlong [TinySamples First]]]]]:=
   PCStrictCut.prefix choices inputs result p (k::tail) Run Along Split Nonempty.
 have Cut:samples inputs=cat (samples tiny) (k::tail) by rewrite TinySamples.
 have Length:size (samples tiny)<=n.
 { rewrite TinySamples. rewrite size_rcons in Bound. exact Bound. }
 have Rq:=limit_cut n tiny _ Cut First Length IH.
 have LocalFields:=memory_fields_cut _ _ _ _ Cut First Fields.
 have Region:=regions choices tiny ret TinyRun TinyAlong LocalFields Rq.
 have Head:=front_cut _ _ _ _ Cut First Front.
 have LocalRoutes:=routes_cut _ _ _ _ _ Cut First Routes.
 have Counter:=RFPortJointBatch.RFJointStrictTickets.covers_cut _ _ _ _ _ Cut First Windows.
 have All:=events choices tiny ret TinyRun TinyAlong Head LocalRoutes Region Rq (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ tiny _ Cut First Reads) Counter.
 have Cases:=cases_before choices tiny ret TinyRun TinyAlong Head LocalRoutes Region
   (RFJointEventStall.strict _ _ All).
 have Tickets:=dispatch choices tiny ret TinyRun TinyAlong Head LocalRoutes Region All (RFJointIRQFootprint.cut choices inputs RFJointJumpBase.effects _ tiny _ Cut First Reads) Counter.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [older [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Unique:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log D.
 have Eq:q::lane_store v::past=lane_store w::lane_store v::older:=
   f_equal (fun h:seq Store.t=>behead h) Unique.
 have EndTiny:samples tiny=cat p [::] by rewrite cats0.
 have Earlier:=PCStrict.history RFJointJumpBase.effects RFJointJumpBase.valid choices tiny ret
   TinyRun TinyAlong Head Cases Tickets start p s1 _ (proj2 (First start) Init) B [::] EndTiny.
 rewrite -Eq in Earlier.
 have Base:=RFJointDataBase.old_values RFJointJumpBase.effects RFJointJumpBase.valid
   choices _ start _ s2 (lane_store u) (q::lane_store v::past) Init Log Earlier.
 have HeadLog:RFObservation.logged choices start xs prev past.
 { have E:past=older:=f_equal (fun h:seq Store.t=>behead (behead h)) Eq.
   by rewrite E. }
 have Slot:q=lane_store w:=f_equal (fun h:seq Store.t=>head (lane_store w) h) Eq.
 subst q.
 have LogX:=RFObservation.append _ _ _ _ _ _ _ _ HeadLog EX (view_root v).

 have [Unit Good]:=RFJointIssuedAlignment.anchored v w u _ start _ past Init Log Live xs HeadLog LogX.
 have AllRows: RFJointIssuedAlignment.classified past=true ->
   forall load r,List.In r (MemoryLaneReports.MemoryLaneReports.bank load) ->
   is_zero (Store.acc (RFPortJointReportRows.RFJointReportRows.decode r) (lane_store u))=false ->
   RFJointPageHistory.write (lane_store v)= ~~load /\
   (Store.acc 8356%num (lane_store v)=RFJointDataBase.base (lane_store u) r /\
    RFLoadIssue.held (lane_store v)=Store.acc 52564%num (lane_store u)) /\
   RFJointIssuedAlignment.aligned (lane_store w) (lane_store v) past=
     RFJointOffsetAddress.aligned
       (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) (lane_store u) r.
 { move=> On load r In Hit.
   have SX:=RFStorage.snapshot v. have SY:=RFStorage.snapshot u.
   have U:Store.acc 8367%num (lane_store v)=from_nat 3 1.
   { apply/eqP. exact (Logic.eq_trans (Logic.eq_sym Unit) On). }
   have K:=N.all_list_member _ _ _ _ (RFJointOffsetAddress.checked load) In.
   have [Real _]:=MemoryLaneDecode.MemoryLaneDecode.unique SY _ K Hit.
   have [I _]:=CSRPortThreeView.CSRPortThreeView.committed v w u (negbTE Live) Real.
   change (Store.acc 19145%num (lane_store u)=
     CSRPortThreeView.CSRPortThreeView.payload (Store.acc 76035%num (lane_store v))) in I.
   have Word:Store.acc 19145%num (lane_store u)=nbits.NBitsDef.low 32 (Store.acc 8408%num (lane_store v)).
   { rewrite I. unfold lane_store.
     rewrite (path_value SX _ _ _ _ EventPortSignals.EventPortSignals.dut).
     rewrite /CSRPortThreeView.CSRPortThreeView.payload -(@low_as_extract 32 _ Logic.eq_refl)
       !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
     by rewrite (low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true:32<=64)). }
   split;first exact (proj2 (RFJointAccessSize.amount v SY _ start _ past Init LogX U Word load r In Hit)).
   have [Sources [Offset _]]:=RFJointMemoryInputs.actual v w u _ start _ past _ Init Log Earlier Live U Word K Hit xs HeadLog LogX.
   split;first exact (conj (Logic.eq_trans (Sources load r In Logic.eq_refl) (Logic.eq_sym (Base r))) Offset).
   have AgreeSize:=RFJointAccessSize.agreement v SY _ start _ past Init LogX U Word load r
       (lane_store w) In Hit (Sources load r In Logic.eq_refl) Offset.
   have Imm:=RFJointOffsetPacket.actual SY _ K Live Hit.
   rewrite Good AgreeSize.
   unfold RFJointDataBase.aligned,RFJointDataBase.sum3,RFJointDataBase.offset,
      RFJointOffsetAddress.aligned,RFJointOffsetAddress.sum3.
   by rewrite Imm (low_low _ (Logic.eq_refl true:3<=64)). }
 have Tag:=RFJointIPFWires.visible choices inputs result Run start xs i j k tail prev s0 s1 s2 past
   v w u Init Seq HeadLog EX Live.
 have Fetched:=proj2 (RFJointFetchCondition.iff_success (RFStorage.snapshot u)) Fetch.
 have Clean:=RFJointNoATrace.source choices inputs start xs (i::j::k::tail) _ _ _ _ v Init Along Seq Trace.
 have Stack:forall f pkt,RFCSRPush.issued f past=Some (pkt,true) -> RFJointStackPacket.admissible pkt.
 { move=> f pkt Push. exact (RFJointStackPacket.issued _ _ _ Init Along _ _ _ _ Push _ _ _ HeadLog Seq). }
 have Classify:=RFJointMemoryClass.equivalent v w u _ start _ past Init HeadLog LogX Live Tag Blocked Fetched Clean Stack.
 have Minimal:=proj1 (RFJointPageScope.reduce (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) (lane_store w) past choices _ start xs _ _ _ _ v (lane_store u) Init Trace Classify) Data.
 have Correspond:=RFJointPageHistory.direction choices inputs start Init Along xs (i::j::k::tail)
   prev past _ _ _ v Seq HeadLog.
 have Pulse:=RFJointPageCommit.observed choices inputs start xs i j k tail prev s0 s1 s2 past
   v w u Init Along Seq HeadLog (negbTE Live) Unit.
 have Pair:=proj2 (RFJointPageReduce.restore _ _ _ _ _ Pulse Correspond
   (fun A load r In Hit=>proj1 (AllRows A load r In Hit))) Minimal.
 have Previously:=proj2 (RFJointAccessReduce.restore _ _ _ _ _
   (fun A load r In Hit=>proj2 (proj2 (AllRows A load r In Hit)))) Pair.

 have Wake:=RFJointIssuedAlignment.expand v w u _ start _ past Init Log Live
   (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) xs HeadLog LogX.
 have Expand:=RFJointDataDirection.expand (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u))
    choices inputs start xs i j k tail prev s0 s1 s2 past v w u Init Along Seq HeadLog Live EX.
 have Issued:=RFJointPhysicalLow.issued choices inputs start xs i j k tail prev s0 s1 s2 past
    v w u Init Along Seq HeadLog Live.
 have ByWord:=RFJointOffsetAddress.expand (RFStorage.snapshot u)
    (RFJointDataBase.before (lane_store w::lane_store v::past) (lane_store u)) Live (lane_store v) past Issued.
 split;last first.
 { have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Seq Trace.
   refine (RFJointFaultAddress.from_issue v (RFStorage.snapshot u) Idle _).
   move=> load r In Hit.
   have At:RFPortJointReportRows.RFJointReportRows.decode r \in RFJointMemoryClass.gates.
   { apply N.list_in_to_mem. apply List.in_map. apply List.in_or_app.
     destruct load;[by left|by right]. }
   have Active:=Logic.eq_trans Classify (RFJointMemoryClass.picked _ _ At Hit).
   exact (proj1 (proj2 (AllRows Active load r In Hit))). }
 split;first exact Blocked. split;first exact Legal. split;first exact Fetch.
 exact (proj2 (RFJointDataConditions.switch _ _ (lane_store v) (lane_store u) past Base)
    (proj1 Expand (proj1 ByWord (proj1 Wake Previously)))).
Qed.
Theorem restore_bases:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (request choices).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Seq Trace EX Mid WB.
 exact (all_short (size (rcons (rcons (rcons xs i) j) k)) start xs i j k tail prev s0 s1 s2
   v w u Init Seq Trace EX Mid WB (leqnn _)).
Qed.
End EarlierReads.
Definition narrowed choices inputs :=
 fields choices inputs /\ RFJointIRQFootprint.historical choices inputs RFJointJumpBase.effects.
Section Joint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Routes:PCShort.routes RFJointJumpBase.effects choices inputs.
Hypothesis Fields:narrowed choices inputs.
Hypothesis Prior:CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs (prior_request choices).
Hypothesis Windows:RFJointCoverage.covers choices inputs RFJointCoverage.required.
Let Reads:=proj2 Fields.
Let Requests:=restore_bases choices inputs result Run Along Front Routes (proj1 Fields) Prior Reads Windows.
Let Regions:=regions choices inputs result Run Along (proj1 Fields) Requests.
Let Commits:=events choices inputs result Run Along Front Routes Regions Requests Reads Windows.
Theorem joint :
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result) /\
 RFIMC.nonzero_gprs choices inputs result /\
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices (R.observation_phase inputs) (C.final_state result) /\
 (RFJointCSRFinal.registers choices inputs result <-> RFJointIRQOutcome.outputs choices inputs result).
Proof.
 have [PC GPR]:=RFJointIRQStrictTickets.joint choices inputs result Run Along Front Routes Regions Commits Reads Windows.
 exact (conj PC (conj GPR (conj
   (RFJointIRQOutcome.assertion10 choices inputs result Run Along Front Routes Regions Commits Reads Windows)
   (RFJointIRQOutcome.exact_registers choices inputs result Run Along Front Routes Regions Commits Reads Windows)))).
Qed.
End Joint.
End RFJointIRQWindow.

Module RFJointFrontConsumer.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCAdjacency.CSRPortPCAdjacency CSRPortPCPulse.CSRPortPCPulse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

(* Capture is reversible at a ready consumer.  This concerns the actual
   selected PC value, rather than every fragment of a prediction packet. *)
Theorem demand_from_tracks
 {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1) past:
 tracks (lane_store w::lane_store v::past) ->
 demand (lane_store v) (lane_store w) past.
Proof.
 move=> Track [Live Clear] Enable.
 have Eq:=Track (conj Live Clear).
 change (pc (Store.acc 76112%num (lane_store w))=
   if fires (lane_store w) then next (lane_store w) (lane_store v::past)
   else pending (lane_store v::past)) in Eq.
 rewrite (capture v w Enable) /next Clear in Eq.
 exact Eq.
Qed.

Definition tracked choices inputs :=
 forall start xs final stores rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final stores ->
 ScopePCEntry.used choices inputs start stores -> tracks stores.

(* An exact reformulation of the existing entry contract.  No architectural
   acceptance follows until the selected consumer is tied to an original
   enabled observation. *)
Theorem issued_iff choices inputs:
 ScopePCEntry.issued choices inputs <-> tracked choices inputs.
Proof.
 split.
 - move=> Issue start xs final stores rest Init Split Log Use.
   exact (ScopePCEntry.history choices inputs start xs final stores
     Issue Init Log rest Split Use).
 move=> Track start xs final y x past rest Init Split Log Use.
 have Good:=Track start xs final (y::x::past) rest Init Split Log Use.
 have [p [prev [i [w [Tail [Y _]]]]]]:=
   CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [prev0 [j [v [_ [X _]]]]]]:=
   CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 subst y x.
 exact (demand_from_tracks v w past Good).
Qed.

End RFJointFrontConsumer.

Module RFJointFrontUse.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCAdjacency.CSRPortPCAdjacency CSRPortPCPulse.CSRPortPCPulse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

(* A used entry is actually ready.  The holds in the reverse-use chain
   preserve both validity and absence of flush from the later consumer. *)
Theorem witnessed choices inputs start stores:
 ScopePCEntry.used choices inputs start stores ->
 exists xs final,
 RFObservation.logged choices start xs final stores /\
 match stores with x::_ => ready x | [::] => False end.
Proof.
 move=> Use.
 induction Use as
  [xs rest final u w x past Split Log Fire|
   y x past Use IH Enable].
 - have [p [prev [i [uv [Tail [U _]]]]]]:=
     CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
   have [q [prev1 [j [wv [Old [W _]]]]]]:=
     CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
   have [r [prev2 [k [xv [_ [X _]]]]]]:=
     RFProduct.peel _ _ _ _ _ _ Old.
   subst u w x.
   exists q,prev1. split;first exact Old.
   exact (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [xs [final [Log [Live Clear]]]]:=IH.
 have [p [prev [i [w [Tail [Y _]]]]]]:=
   CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [prev0 [j [v [_ [X _]]]]]]:=
   CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 subst y x.
 have [_ Was]:=RFJointEntryHistory.previous v w Enable Live.
 exists p,prev. split;first exact Tail.
 exact (conj Was (CSRPortPCFlush.CSRPortPCFlush.unflushed v w Live)).
Qed.
Theorem ready_on_use choices inputs start x past:
 ScopePCEntry.used choices inputs start (x::past) -> ready x.
Proof.
 move=> Use. have [xs [final [_ Ready]]]:=witnessed _ _ _ _ Use.
 exact Ready.
Qed.
End RFJointFrontUse.

Definition irq_strict_audit :=
 (@RFJointIRQStrictTickets.before_edge,
  @RFJointIRQStrictTickets.ledger,
  @RFJointIRQStrictTickets.cases_before,
  @RFJointIRQStrictTickets.dispatch,
  @RFJointIRQStrictTickets.joint,
  @RFJointIRQOutcome.Packets,
  @RFJointIRQOutcome.assertion10,
  @RFJointIRQOutcome.residuals,
  @RFJointIRQOutcome.exact_registers,
  @RFJointFrontUse.witnessed,
  @RFJointFrontUse.ready_on_use,
  @RFJointIRQWindow.restore_bases,
  @RFJointIRQWindow.events,
  @RFJointIRQWindow.joint,
  @RFJointFrontConsumer.demand_from_tracks,
  @RFJointFrontConsumer.issued_iff).
Print Assumptions irq_strict_audit.
