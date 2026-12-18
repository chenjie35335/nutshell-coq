From NutFixed Require Export CSRPortPCSourcePrefix.
Import NutProof.MscratchWriteOwnerZero.
Import NutFixed.TLBStartup NutFixed.PCPortCursor NutFixed.EventPortHistory NutFixed.CSRPortWindow NutFixed.CSRIdPredicates NutFixed.RFPortLoadHistoryPattern NutFixed.RFPortLoadReference NutFixed.RFPortJointLoadFUClear NutFixed.CSRPortPCRemap NutFixed.CSRPortDecoderPaths NutFixed.CSRPortDecoderTable NutFixed.RFPortJointKindInverse NutFixed.CSRPortPriority NutFixed.CSRPortDecoderOverride NutFixed.RFPortJointField NutFixed.RFPortJointWBEvaluate NutFixed.RFPortJointWBPriority NutFixed.PCPortRegisters NutFixed.CSRPortEventQueueBanks NutFixed.CSRPortEventQueueRead NutFixed.CSRPortEventQueuePushTypes NutFixed.CSRPortEventQueuePush NutFixed.CSRPortEventQueueStep NutFixed.CSRPortQueueCursor NutFixed.CSRPortEventQueuePaths NutFixed.CSRPortEventIRQSlices NutFixed.CSRPortVectorBits NutFixed.CSRPortAsyncBits NutFixed.CSRPortEventClear NutFixed.CSRPortIssueRegisters NutFixed.RFPortJointNoAGates NutFixed.RFPortJointClockPins NutFixed.RFPortJointPageTypes NutFixed.RFPortJointRegisterLinkTypes NutFixed.RFPortJointJumpTags NutFixed.RFPortJointJumpKind NutFixed.RFPortJointJumpLink NutFixed.RFPortAdd NutFixed.DUTAdd64Actual NutFixed.CSRPortIFUJumpGate.
Import CheckerRows.CheckerRows.
Import ForwardNodes.ForwardNodes.
From Coq Require Import PeanoNat.
Import NutFixed.RFPortJointImmRoutes.
Import NutProof.DecoderMaskDisjoint.
Import NutFixed.FixedCSRTypePath NutFixed.RFPortShiftRef NutFixed.RFPortCompare NutFixed.RFPortJointFormatRef NutFixed.CSRPortPCBitsControl NutFixed.CSRPortPCOffsetHistory NutFixed.CSRPortPCOffsetPair NutFixed.CSRPortPCOffsetWord NutFixed.CSRPortPCResident NutFixed.CSRPortHistoryExtras NutFixed.PCPortQueue NutFixed.CSRPortPCPattern NutFixed.CSRPortPCPatternGate NutFixed.CSRPortPCOperands NutFixed.CSRPortPCCompactBits NutFixed.CSRPortPCCompactPath NutFixed.CSRPortQueueRead NutFixed.CSRPortQueuePush NutFixed.CSRPortPCCompactReg NutFixed.CSRPortPCShortKind NutFixed.CSRPortPCSmallFormat NutFixed.CSRPortPCBlankPath NutFixed.CSRPortPCIndirectSlot NutFixed.CSRPortPCSubstitute NutFixed.CSRPortPCIndirectHit NutFixed.CSRPortPCIndirectKind NutFixed.CSRPortPCIndirectRS NutFixed.CSRPortPCShortRS NutFixed.RFPortForwardQueueRead NutFixed.RFPortForwardQueuePush NutFixed.RFPortForwardQueueFields.
Import NutProof.DecoderMaskSemantics.
Import NutFixed.FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import DecoderMaskSemantics.DecoderMaskSemantics.
Import NutFixed.RFPortJointSignature NutFixed.RFPortJointSignatureMask NutFixed.RFPortJointSignatureBits NutFixed.RFPortJointSignatureConflict NutFixed.RFPortJointSignatureExtras NutFixed.RFPortJointNonwriter NutFixed.RFPortJointNonwriterMask NutFixed.RFPortJointOverlaps NutFixed.RFPortJointOffRows NutFixed.RFPortJointRS1Mux NutFixed.RFPortJointDestinationPick NutFixed.RFPortJointDestFull NutFixed.RFPortJointDestTrace NutFixed.RFPortJointRightNonwriter NutFixed.RFPortJointRightNonwriterMask NutFixed.RFPortJointRightOffRows NutFixed.RFPortJointRightSignatureFlags NutFixed.RFPortJointRS2Mux NutFixed.RFPortJointCompressedIndex NutFixed.RFPortJointDestPrime NutFixed.RFPortJointDestBits.
From Coq Require Import Lia.
Import NutProof.IndexedRegisterFrames NutProof.ValueFlowCertificates NutProof.ValueFlowTypedTargets NutProof.ImmediatePayloadNodeSemantics.
Import NutFixed.RFPortCSRFormat NutFixed.RFPortCSRImmediate NutFixed.RFPortForwardDecode NutFixed.RFPortJointCMRightArms NutFixed.RFPortJointCMRightSelector NutFixed.RFPortJointCMRightBus NutFixed.RFPortJointCRightTable NutFixed.RFPortJointCompressedRFTable NutFixed.RFPortJointCompressedRFArms NutFixed.RFPortJointCompressedRFBus NutFixed.RFPortJointCompressedRFSelector NutFixed.RFPortJointWBPrime NutFixed.RFPortCSRInputs NutFixed.CSRPortPCIndirectDispatch NutFixed.CSRPortPCBlankLink NutFixed.CSRPortPCOffsetControl NutFixed.CSRPortPCFlowCases NutFixed.CSRPortPCPatternCodec NutFixed.CSRPortPCJumpLeft NutFixed.CSRPortPCPatternKind NutFixed.CSRPortPCUniqueImmediate NutFixed.CSRPortPCSlot NutFixed.CSRPortIFUExecUnit NutFixed.CSRPortPCOverride NutFixed.CSRPortPCWordValid NutFixed.CSRPortPCDirect NutFixed.CSRPortPCCompactDecode NutFixed.CSRPortPCWarm NutFixed.RFPortJointPCFetch NutFixed.DUTFrontendPipelineHistory NutFixed.FrontendPCTransport NutFixed.CSRPortPCBrIdxStore NutFixed.CSRPortPCBrIdxCapture NutFixed.CSRPortPCRegisters NutFixed.CSRPortPCCapture NutFixed.CSRPortPCForecast NutFixed.CSRPortPCForecastTransport NutFixed.CSRPortPCBrIdxFront NutFixed.RFPortJointPCOrigin NutFixed.CSRPortPCBrIdxHistory NutFixed.CSRPortPCBrIdxFields NutFixed.CSRPortPCPredFields NutFixed.CSRPortIFUIndexReplay NutFixed.CSRPortIFUIndexSource NutFixed.CSRPortPCReadyOrigin.
Import NutProof.TypeFlowCertificates.
Import NutFixed.RFPortJointBits NutFixed.CSRPortFrontendRoute NutFixed.CSRPortIFUTagTypes NutFixed.CSRPortIFUCacheTypes NutFixed.IBF91Cone NutFixed.CSRPortIFUReadyTypes NutFixed.CSRPortIFUFlagTypes NutFixed.CSRPortIFUBranchSteps NutFixed.EventPortSignals NutFixed.EventPortDelay NutFixed.CSRPortPCActualSize NutFixed.CSRPortPCBrIdxLink NutFixed.CSRPortPCBrIdxActual NutFixed.CSRPortPCReadyLink NutFixed.CSRPortIFUBranchDecision NutFixed.PCPortTypes NutFixed.RFPortJointImmWidths NutFixed.RFPortJointImmValue NutFixed.CSRPortDelegation NutFixed.CSRPortModeConditions NutFixed.CSRPortTrapPulse NutFixed.CSRPortEventPacked NutFixed.CSRPortEventTrace NutFixed.CSRPortTrapDestination NutFixed.EventPortVector NutFixed.CSRPortIFUTrapOwner NutFixed.CSRPortEventPacket NutFixed.CSRPortPCOverrideClean NutFixed.CSRPortDecoderFault NutFixed.CSRPortIFUIntrFlags NutFixed.CSRPortReturnActive NutFixed.CSRPortCommandReady NutFixed.CSRPortIFUFlags NutFixed.CSRPortIFUResolvedFU NutFixed.CSRPortIFUJumpTypes NutFixed.CSRPortDecode NutFixed.CSRPortPCTrapMath NutFixed.CSRPortTrapHistory NutFixed.EventPortSources NutFixed.CSRPortCommandTable NutFixed.CSRPortOpcode NutFixed.CSRPortModeLogic NutFixed.CSRPortALU NutFixed.DUTIssuePCContract NutFixed.RFPortJointPC NutFixed.RFPortJointEntryHistory NutFixed.CSRPortEntryRegister NutFixed.CSRPortPCSpan NutFixed.CSRPortPCFrame NutFixed.CSRPortPCEdges NutFixed.CSRPortPCToken NutFixed.CSRPortPCIntakeStep NutFixed.CSRPortPCIBFCells NutFixed.CSRPortPCIBFFlush NutFixed.CSRPortPCClock NutFixed.CSRPortPCIntakeReplay NutFixed.CSRPortPCReplay NutFixed.CSRPortPCIBFTrace NutFixed.CSRPortIFUPop NutFixed.CSRPortIFULatest NutFixed.CSRPortPCSelected NutFixed.CSRPortPCSeat NutFixed.CSRPortModeTime NutFixed.CSRPortIFUSuccessor NutFixed.CSRPortIFUForcedBoundary NutFixed.CSRPortIFUJumpHistory NutFixed.CSRPortPCIntakeSpan NutFixed.CSRPortPCIBFMode NutFixed.CSRPortPCFIFO NutFixed.CSRPortPCIBFPhase NutFixed.CSRPortPCIBFPulse NutFixed.CSRPortPCIBFGo NutFixed.CSRPortPCIBFStep NutFixed.CSRPortPCIntake NutFixed.CSRPortIFUOffsets NutFixed.CSRPortIFUCursor NutFixed.CSRPortPCFetchFrontier NutFixed.CSRPortIFUPull NutFixed.CSRPortPCIBFBridge NutFixed.CSRPortIFUAlignment NutFixed.CSRPortIFUAddress NutFixed.CSRPortPCIBFResult NutFixed.CSRPortPCIBFForecast NutFixed.CSRPortPCIBFOffset NutFixed.CSRPortIFUCrossLatch NutFixed.CSRPortIFUFire NutFixed.CSRPortIFUCrossState NutFixed.CSRPortIFUNextRegion NutFixed.CSRPortPCIBFCommands NutFixed.CSRPortIFUCrossHistory NutFixed.CSRPortIFUWaitFailure NutFixed.CSRPortIFUStableHistory NutFixed.CSRPortPCFetchTrace NutFixed.CSRPortIFUOrdered NutFixed.CSRPortPCFetchSuffix NutFixed.CSRPortPCFetchWalk NutFixed.CSRPortIFUDeferredHistory NutFixed.CSRPortIFUHistorical91 NutFixed.CSRPortIFUForcedOrigin NutFixed.CSRPortIFURequestOwner NutFixed.CSRPortIFURequests NutFixed.CSRPortIFUPredictRoute NutFixed.CSRPortIFUControl NutFixed.CSRPortIFULine NutFixed.CSRPortIFUGoCases NutFixed.CSRPortIFUBoundaryFacts NutFixed.CSRPortPCChoice NutFixed.CSRPortIFUHalf NutFixed.CSRPortIFUHalfHistory NutFixed.CSRPortIFUSequenceProof NutFixed.CSRPortIFUHalfStep NutFixed.CSRPortIFUAdvance NutFixed.CSRPortIFULower NutFixed.CSRPortIFUWaitPosition NutFixed.CSRPortPCDestination NutFixed.CSRPortIFUObservedSum NutFixed.CSRPortIFUActualChoice NutFixed.CSRPortPCSequential NutFixed.CSRPortPCStride NutFixed.CSRPortPCBranch NutFixed.CSRPortPCFixed NutFixed.CSRPortIFUBranchAdvance NutFixed.CSRPortPCJumpObserved NutFixed.CSRPortPCJumpSources NutFixed.CSRPortPCTrapAnchor NutFixed.CSRPortPCTrapTarget NutFixed.CSRPortPCTrapReference NutFixed.CSRPortPCTrapObserved NutFixed.CSRPortPCMtvec NutFixed.CSRPortPhysical NutFixed.CSRPortAnchors NutFixed.CSRPortIFUReadyEven NutFixed.CSRPortPCObservedFuture NutFixed.CSRPortIFUFutureEven NutFixed.CSRPortIFUQueueEven NutFixed.CSRPortIFUJumpTarget NutFixed.CSRPortPCIBFPorts NutFixed.CSRPortPCRegular NutFixed.CSRPortPCEpcRule NutFixed.CSRPortPCEpcTarget NutFixed.CSRPortPCEpcAnchor NutFixed.CSRPortPCTrapRule NutFixed.CSRPortPCTrapStored NutFixed.CSRPortPCTrapMatch NutFixed.CSRPortPCSumWidth NutFixed.CSRPortData NutFixed.CSRPortStored NutFixed.RFPortJointFlushLine NutFixed.PCPortReference NutFixed.EventPortCommitRegisters NutFixed.CSRPortCommitReady NutFixed.CSRPortResetWarm NutFixed.CSRPortPCFlush NutFixed.CSRPortPCResolved NutFixed.CSRPortPCAdjacency NutFixed.CSRPortPCResolved77 NutFixed.CSRPortPCResolvedViews NutFixed.CSRPortPCProtocol NutFixed.CSRPortPCEntry NutFixed.CSRPortPCRedirect NutFixed.CSRPortPCObserved NutFixed.CSRPortPCFuture NutFixed.RFPortRun.
Import NutProof.LoInputKeys NutProof.LoEvalInputs NutProof.LoRunPrefixSamples NutProof.LoRootInstances NutProof.LoRFRegisterFacts NutProof.LoRFInitializationFacts NutProof.TLBRegisterProjection NutProof.X0ConnectionEquations.
Import NutFixed.ResetExecution NutFixed.PCRegisterCapture NutFixed.CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
Import NutFixed.CSRPortZeroRead NutFixed.CSRPortRS1 NutFixed.CSRPortRS1Bank NutFixed.RFPortReference NutFixed.DUTAdd64Cone NutFixed.ForwardNodes.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.
Import NutFixed.FixedNutCoreModel.
Import NutProof.LoExpressionFacts NutProof.ParameterizedRFTransitionCone.
Import NutFixed.UpdatedStatic NutFixed.CheckerRows NutFixed.CheckerSnapshot NutFixed.CheckerWiring NutFixed.MemoryDataRequest NutFixed.EventPortCommit NutFixed.TLBExecution NutFixed.ActualEdgeSnapshot NutFixed.RFPortObservation NutFixed.RFPortProduct NutFixed.RFPortJoint NutFixed.RFPortJointOperands NutFixed.RFPortJointGrant NutFixed.RFPortJointGranted NutFixed.RFPortJointWritePulse NutFixed.RFPortForwardHazard NutFixed.RFPortCSRHistory NutFixed.CSRPortPCPulse NutFixed.CSRPortPCXGate NutFixed.CSRPortLoggedPacket NutFixed.CSRPortLoggedGrant NutFixed.CSRPortPCIndirect NutFixed.RFPortJointCycle NutFixed.RFPortForwardOperands NutFixed.RFPortJointBus NutFixed.RFPortJointReads.


From NutFixed Require Import RFPortJointActive RFPortJointTicket RFPortCommit RFPortIMC
 RFPortLocalStep RFPortJoint RFPortReference RFPortObservation CSRPortLog EventPortCommitRegisters.
Module PCStrict.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCFuture.CSRPortPCFuture CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition guard old choices start path (_ _:C.circuit_state) final x y :=
 CSRPortData.CSRPortData.active y 11610%num=true -> CSRPortData.CSRPortData.active y 19315%num=true ->
 forall w past,RFObservation.logged choices start path final (y::w::x::past) ->
 RFJointCycle.all_before old (w::x::past) -> ordered (w::x::past).

Definition bounded choices inputs n:=CSRPortModeTime.CSRPortModeTime.windows choices inputs
 (fun start path s0 s1 final x y=>size path<=n ->
  CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices start path s0 s1 final x y).
Lemma shorten old choices inputs start xs states stores:
 RFObservation.logged choices start xs states stores ->
 forall rest,samples inputs=cat xs rest -> RFJointCycle.all_before old stores ->
 forall ys suffix final earlier,samples inputs=cat ys suffix -> size ys<=size xs ->
 RFObservation.logged choices start ys final earlier -> RFJointCycle.all_before old earlier.
Proof.
 move=> Log. induction Log as [|prefix previous prior0 i states st Log IH Eval Root].
 - move=> rest Cut Earlier ys suffix final earlier Split Bound Old.
   destruct ys as [|j ys];last by [].
   have Empty:RFObservation.logged choices start [::] start [::]:=RFObservation.empty _ _.
   rewrite (CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Old Empty). exact Earlier.
 move=> rest Cut Earlier ys suffix final earlier Split Bound Old.
 move:Bound. rewrite leq_eqVlt. move=> /orP [/eqP Eq|Short].
 - have Same:=f_equal (take (size ys)) (Logic.eq_trans (Logic.eq_sym Split) Cut).
   rewrite (@take_size_cat C.sample (size ys) ys suffix Logic.eq_refl) (@take_size_cat C.sample (size ys) (rcons prefix i) rest (Logic.eq_sym Eq)) in Same.
   subst ys. have Whole:=RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root.
   rewrite (CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Old Whole). exact Earlier.
 have Cut0:samples inputs=cat prefix (i::rest) by rewrite Cut -cats1 -catA.
 have Prev:RFJointCycle.all_before old prior0.
 { move=> e Member. exact (proj1 (Earlier e Member)). }
 rewrite size_rcons ltnS in Short.
 exact (IH _ Cut0 Prev _ _ _ _ Split Short Old).
Qed.
(* A ticket is requested only at a real aligned retirement. The incoming
   prefix excludes the reference sample u. No current alignment is requested. *)
Definition dispatch (old:RFJoint.rule) choices inputs:=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs states (u::w::x::older) ->
 RFJointCycle.all_before old (w::x::older) -> ordered (w::x::older) ->
 bounded choices inputs (size xs) -> RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 exists f,RFJointTicket.footprint u x f /\
  forall e,List.In e ReferenceLayout.lanes ->
    ReferenceLayout.index e=RFJointTicket.rd u f ->
    RFLocalStep.wrote (ReferenceLayout.index e) w=true -> old e u w (x::older).
Section Joint.
Variable old:RFJoint.rule.
Hypothesis Valid:RFJoint.proved old.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Cases:CSRPortPCSources.checked old choices inputs.
Theorem step:ScopePCObservedFuture.source old choices inputs.
Proof.
 exact (CSRPortPCChecked.source old choices inputs result Run Along
   (conj Front (CSRPortPCSources.derive old (CSRPortPCIndirectLeft.CSRPortPCIndirectLeft.base old Valid)
     (CSRPortPCDecisionRead.aligns old Valid) choices inputs result Run Cases))).
Qed.
Section Restricted.
Hypothesis LocalSource:ScopePCObservedFuture.source old choices inputs.
Lemma previous_from start xs final stores:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest ->
 RFJointCycle.all_before old (behead stores) ->
 needed choices inputs start stores ->
 adjacent (behead stores) /\ targets (behead stores) /\
 (later choices inputs start stores -> targets stores).
Proof.
 move=> Init Log. induction Log as [|prefix previous prior i states st Log IH Eval Root].
 - move=> rest _ _ _. exact (conj Logic.I (conj Logic.I (fun _=>Logic.I))).
 move=> rest Split Earlier Need. have Cut:samples inputs=cat prefix (i::rest) by rewrite Split -cats1 -catA.
 have Whole:=RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root.
 have Later:=shift _ _ _ _ _ _ _ _ Split Whole Need.
 have Short:RFJointCycle.all_before old (behead prior).
 { change (RFJointCycle.all_before old prior) in Earlier.
   destruct prior as [|t ys];first exact Earlier.
   move=> e In. exact (proj1 (Earlier e In)). }
 have [A [B T]]:=IH (i::rest) Cut Short (use _ _ _ _ Later). have Y:=T Later.
 destruct prior as [|w past].
 - exact (conj Logic.I (conj Logic.I (fun _=>conj Logic.I Logic.I))).
 have N:=LocalSource _ _ _ _ _ _ _ Init Split Whole Earlier A Y.
 have Prior:adjacent (w::past):=conj (fun Live=>proj1 (N Live)) A.
 have [Old Eq]:=chain _ _ _ _ _ _ _ Run Log _ Cut Prior Y.
 split;first exact Prior. split;first exact Y. move=> Rest. split;last exact Y.
 move=> Live. refine (proj2 (N Live) _ Rest). split;first exact Old.
 change (expected (w::past)=Some (head w)).
 by rewrite (Eq ltac:(discriminate)) (proj1 (N Live)).
Qed.
Lemma prior_from start xs final u w past rest :
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::past) ->
 RFJointCycle.all_before old (w::past) -> observing u ->
 ordered (w::past).
Proof.
 move=> Init Split Log Earlier Active.
 have [A [B _]] :=previous_from _ _ _ _ Init Log _ Split Earlier (or_introl Active).
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [_ [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [Ref Dut]:=pulse wv uv. rewrite -U -W in Ref Dut.
 have Live:fires w=true.
 { case:Active=>[On|On];first by rewrite -Dut On. by rewrite -Ref On. }
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [E H]:=chain _ _ _ _ _ _ _ Run Tail _ Cut A B.
 split;first exact E.
 change (expected (w::past)=Some (head w)).
 by rewrite (H ltac:(discriminate)) (proj1 A Live).
Qed.

Theorem traps_from:CSRPortModeTime.CSRPortModeTime.windows choices inputs (guard old choices).
Proof.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 move=> On _ middle past Log Earlier.
 refine (prior_from _ _ _ _ _ _ rest Init _ Log Earlier (or_intror On)).
 by rewrite Split -!cats1 -!catA.
Qed.
Theorem through_from start xs states stores rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs states stores ->
 RFJointCycle.all_before old stores ->
 bounded choices inputs (size xs).+1.
Proof.
 move=> Init Cut Log Earlier base prefix i0 i1 i2 tail prev s0 s1 s2 v w u First Split Trace EX Mid WB Bound Live Fault middle past Hist.
 have Same:start=base.
 { unfold ProtocolRun.initial_run in Init,First. exact (Some_inj (Logic.eq_trans (Logic.eq_sym Init) First)). }
 subst base.
 have Parts:samples inputs=cat (rcons (rcons (rcons prefix i0) i1) i2) tail
   by rewrite Split -!cats1 -!catA.
 have [p [st [i [view [Old [_ [P _]]]]]]]:=peel _ _ _ _ _ _ Hist.
 have Left:samples inputs=cat p (i::tail) by rewrite Parts P -cats1 -catA.
 rewrite P size_rcons in Bound. change (is_true (size p<=size xs)) in Bound.
 have Prev:=shorten _ _ _ _ _ _ _ Log _ Cut Earlier _ _ _ _ Left Bound Old.
 exact (prior_from _ _ _ _ _ _ _ Init Parts Hist Prev (or_intror Live)).
Qed.
End Restricted.
Definition previous:=previous_from step.
Definition prior:=prior_from step.
Definition traps:=traps_from step.
Definition through:=through_from step.
Hypothesis Tickets:dispatch old choices inputs.
Theorem advance start xs states u past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs states (u::past) ->
 RFJointCycle.all_before old past ->
 forall e,List.In e ReferenceLayout.lanes ->RFJoint.aligned_step old e u past.
Proof.
 move=> Init Split Log Earlier e Member.
 apply (RFJointActive.step old e _ _ _ _ _ _ _ Init Log).
 destruct past as [|w tail];first exact Logic.I.
 destruct tail as [|x older];first exact Logic.I.
 move=> Live Fire Own EX.
 have Order:=prior _ _ _ _ _ _ _ Init Split Log Earlier (or_intror (negbT Live)).
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [p0 [st0 [i0 [view0 [Older [_ [Full _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p0 (i0::rest) by rewrite Split Full -cats1 -catA.
 have Origins:bounded choices inputs (size xs).
 { rewrite Full size_rcons. exact (through _ _ _ _ _ Init Cut Older Earlier). }
 have [f [Foot Lane]]:=Tickets _ _ _ _ _ _ _ _ Init Split Log Earlier Order Origins Live Fire Own EX.
 subst u w x.
 exact (RFJointTicket.transfer xv wv uv old e older Member Live
   (ex_intro _ f (conj Foot (Lane e Member)))).
Qed.
Theorem history start xs final stores:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest -> RFJointCycle.all_before old stores.
Proof.
 move=> Init Log. induction Log as [|prefix previous prior0 i states st Log IH Eval Root].
 - by move=> rest Split e In;exact Logic.I.
 move=> rest Split.
 have Cut:samples inputs=cat prefix (i::rest) by rewrite Split -cats1 -catA.
 have Earlier:=IH _ Cut.
 have Whole:=RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root.
 move=> e Member. split;first exact (Earlier e Member).
 move=> _ _. exact (advance _ _ _ _ _ _ Init Split Whole Earlier e Member).
Qed.
Theorem registers:RFIMC.nonzero_gprs choices inputs result.
Proof.
 apply (RFJointAssertions.all_registers old Valid choices inputs result Run).
 move=> e Member st stores Root [start [Init Log]] On.
 destruct stores as [|u past].
 - unfold ProtocolRun.initial_run in Init.
   have Same:=RFJointActive.nil_log _ _ _ _ Log.
   have [st0 [R0 [Cold _]]]:=CSRPortResetWarm.CSRPortResetWarm.initial _ _ _
      EventPortCommitRegisters.EventPortCommitRegisters.ValidCommit Init.
   rewrite -Same Root in R0. have Eq:=Some_inj R0. subst st0.
   have [st1 [te Snap]]:=S.evaluated _ _ _ _ _ _ Init.
   have R1:=S.root Snap. rewrite -Same Root in R1. have E1:=Some_inj R1. subst st1.
   split;first exact Logic.I.
   change (RFLocalStep.selected e (C.current_values st)=None). unfold RFLocalStep.selected.
   cbn [EventPortCommitRegisters.EventPortCommitRegisters.reg] in Cold.
   case E:(is_zero _);first reflexivity.
   have Bad:=EventPortCommit.EventPortCommit.from_reference Snap E. by rewrite Cold in Bad.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p [::i] by rewrite P -cats1.
 have Earlier:=history _ _ _ _ Init Tail _ Cut.
 have State:=view_root uv. rewrite Root in State. have Same:=Some_inj State.
 change (RFJoint.controls old e past /\ RFJoint.aligned_step old e (C.current_values st) past).
 split;first exact (Earlier e Member).
 rewrite Same. change (RFJoint.aligned_step old e (lane_store uv) past). rewrite -U.
 exact (advance _ _ _ _ _ [::] Init (Logic.eq_sym (cats0 _)) Log Earlier e Member).
Qed.
Theorem source:CSRPortPCFuture.CSRPortPCFuture.source choices inputs.
Proof.
 move=> start xs final u w past rest Init Split Log.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 exact (step _ _ _ _ _ _ _ Init Split Log (history _ _ _ _ Init Tail _ Cut)).
Qed.
Theorem origins:CSRPortModeTime.CSRPortModeTime.windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices).
Proof. exact (CSRPortPCFuture.CSRPortPCFuture.traps _ _ _ Run source). Qed.
End Joint.
End PCStrict.
From firrtl Require Import LoFormalVerification LoFormalResetProtocol.
Module PCStrictCut.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque generated_lo_circuit lo_module_0_stmts C.pending C.reg_ids C.type_env LoFormalCircuit.LoFormalCircuit.eval_module LoFormalCircuit.LoFormalCircuit.run_circuit.
Local Notation crop:=LoFormalVerification.LoFormalVerification.prefix_inputs.
Local Notation words:=LoFormalResetProtocol.LoFormalResetProtocol.reset_words.
Lemma lookup j id inputs :
 C.lookup id (crop j inputs)=option_map (take j) (C.lookup id inputs).
Proof.
 induction inputs as [|[k values] tail IH];first reflexivity.
 change ((if id==k then Some (take j values) else C.lookup id (crop j tail))=
   option_map (take j) (if id==k then Some values else C.lookup id tail)).
 case:(id==k);first reflexivity. exact IH.
Qed.
Lemma reset j n:j<=n ->take j (words n)=words j.
Proof.
 destruct j as [|j];first by rewrite mathcomp.ssreflect.seq.take0. destruct n as [|n];first by [].
 move=> Bound. change (is_true (j<=n)) in Bound.
 change ([::true]::take j (nseq n [::false])=[::true]::nseq j [::false]).
 by rewrite (@take_nseq bits j n [::false] Bound).
Qed.
Lemma repeat_crop j n inputs:j<=n ->crop j (crop n inputs)=crop j inputs.
Proof.
 move=> Bound. unfold LoFormalVerification.LoFormalVerification.prefix_inputs.
 rewrite -map_comp. apply eq_map. move=> [k v] /=. by rewrite (@take_takel bits j n v Bound).
Qed.
Lemma along choices inputs n:
 lo_assumptions_along choices inputs ->n<=LoFormalCircuit.LoFormalCircuit.input_count inputs ->
 lo_assumptions_along choices (crop n inputs).
Proof.
 move=> Along Bound j Pos H.
 rewrite prefix_count (minn_idPl Bound) in H.
 have Hold:=Along j Pos (leq_trans H Bound).
 cbv zeta in Hold |- *. rewrite (repeat_crop j n inputs H). exact Hold.
Qed.
Theorem prefix choices inputs result xs rest:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 samples inputs=cat xs rest ->xs<>[::] ->
 exists small ret,generated_lo_run choices small=Some ret /\
 lo_assumptions_along choices small /\ samples small=xs /\
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start).
Proof.
 move=> Run Along Split Nonempty.
 have Count:size (samples inputs)=LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite /samples size_map size_iota.
 have Bound:size xs<=LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite -Count Split mathcomp.ssreflect.seq.size_cat leq_addr.
 have Pos:0<size xs. { destruct xs;last reflexivity. exact (False_ind _ (Nonempty Logic.eq_refl)). }
 have [Port Word]:=LoFormalResetProtocol.LoFormalResetProtocol.startup_reset_trace
    2%num choices generated_lo_circuit inputs result Run.
 have Check:LoFormalResetProtocol.LoFormalResetProtocol.check generated_lo_reset_policy generated_lo_circuit
    (crop (size xs) inputs)=true.
 { change (LoFormalResetProtocol.LoFormalResetProtocol.top_reset_input generated_lo_circuit 2%num &&
      LoFormalResetProtocol.LoFormalResetProtocol.startup_trace 2%num (crop (size xs) inputs)=true).
   rewrite Port /LoFormalResetProtocol.LoFormalResetProtocol.startup_trace
     lookup Word prefix_count (minn_idPl Bound).
   change ((take (size xs) (words (LoFormalCircuit.LoFormalCircuit.input_count inputs))==words (size xs))=true).
   by rewrite (reset _ _ Bound) eqxx. }
 have Legal:=Along (size xs) Pos Bound.
 cbv zeta in Legal.
 case Success:(LoFormalCircuit.LoFormalCircuit.run_circuit choices generated_lo_circuit (crop (size xs) inputs))=>[ret|] in Legal;
   last exact (False_ind _ Legal).
 exists (crop (size xs) inputs),ret. split.
 - by rewrite /generated_lo_run /LoFormalResetProtocol.LoFormalResetProtocol.run_circuit Check Success.
 split;first exact (along _ _ _ Along Bound).
 split.
 - by rewrite (prefix_samples _ _ Bound) Split (@take_size_cat C.sample (size xs) xs rest Logic.eq_refl).
 move=> start. by rewrite /ProtocolRun.initial_run (prefix_samples _ _ Bound)
   (positive_head_take _ _ _ _ Pos).
Qed.
Theorem windows choices inputs small rest check:
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs check ->
 CSRPortModeTime.CSRPortModeTime.windows choices small check.
Proof.
 move=> Cut Init W start xs a b c t prev s0 s1 s2 v w u First Parts History EX Mid WB.
 refine (W start xs a b c (cat t rest) prev s0 s1 s2 v w u
   (proj1 (Init start) First) _ History EX Mid WB).
 by rewrite Cut Parts -catA.
Qed.
Theorem origins choices inputs small rest:
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 PCStrict.bounded choices inputs (size (samples small)) ->
 CSRPortModeTime.CSRPortModeTime.windows choices small (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices).
Proof.
 move=> Cut Init Bound start xs a b c tail prev s0 s1 s2 v w u First Parts History EX Mid WB.
 refine (Bound start xs a b c (cat tail rest) prev s0 s1 s2 v w u
   (proj1 (Init start) First) _ History EX Mid WB _).
 - by rewrite Cut Parts -catA.
 rewrite Parts !size_rcons mathcomp.ssreflect.seq.size_cat.
 change (is_true ((size xs).+3 <= size xs + (size tail).+3)).
 rewrite !addnS. change (is_true (size xs<=size xs+size tail)). exact (leq_addr _ _).
Qed.
End PCStrictCut.

Module CSRPortPCSourceEndpoint.
Import CheckerRows.CheckerRows.
Theorem assertion77 old (Valid:RFJoint.proved old) choices inputs result:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 ScopeIFUConflicts.avoided choices inputs ->
 CSRPortPCSources.checked old choices inputs ->
 PCStrict.dispatch old choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Along Front Cases Next.
 exact (CSRPortPCFuture.CSRPortPCFuture.assertion77 _ _ _ Run
  (PCStrict.source old Valid choices inputs result Run Along Front Cases Next)).
Qed.
Theorem joint old (Valid:RFJoint.proved old) choices inputs result:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 ScopeIFUConflicts.avoided choices inputs ->
 CSRPortPCSources.checked old choices inputs ->
 PCStrict.dispatch old choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Along Front Cases Dispatch.
 exact (conj (assertion77 old Valid choices inputs result Run Along Front Cases Dispatch)
             (PCStrict.registers old Valid choices inputs result Run Along Front Cases Dispatch)).
Qed.
End CSRPortPCSourceEndpoint.

From NutFixed Require Import CSRPortEventRequests CSRPortEventTrace CSRPortEventPacked
 EventPortSources EventPortVector CSRPortData CSRPortModeTime.
From NutFixed Require Import CSRPortReturnTest CSRPortReturnBoundary CSRPortCommandAlignment
 CSRPortCommandWindow CSRPortAlternate.
Module PCCommandClass.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortPCDestination.CSRPortPCDestination CSRPortReturnBoundary.CSRPortReturnBoundary.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition code k:=match k with
 | Supervisor=>Some true | Machine=>Some false | _=>None end.
Lemma regular z c a b :code a=None ->code b=None ->code (choose z c a b)=None.
Proof. move=> A B. rewrite /choose;by case:(is_zero _). Qed.
Definition tail z base:=
 let g45343:=choose z 45354%num base Supervisor in
 let g45113:=choose z 45344%num g45343 base in
 let g45114:=choose z 45128%num Machine g45113 in
 choose z 45115%num g45114 g45113.
Lemma last_four z base m s:
 Store.acc 45115%num z=[::m] -> Store.acc 45344%num z=[::s] -> code base=None ->
 code (tail z base)=
   (if m && ~~ is_zero (Store.acc 45128%num z) then Some false
    else if s && ~~ ~~ is_zero (Store.acc 45354%num z) then Some true else None).
Proof.
 move=> M S0 Bare. rewrite /tail /choose M S0.
 by case:(is_zero (Store.acc 45128%num z));case:(is_zero (Store.acc 45354%num z));destruct m,s.
Qed.
Definition base s:=
 let g65261:=choose s 65265%num Offset Here in
 let g65109:=choose s 65191%num g65261 Here in
 let g65110:=choose s 65116%num Indirect g65109 in
 let g65017:=choose s 65038%num g65110 g65109 in
 let g65030:=choose s 65032%num Offset g65017 in
 let g65018:=choose s 65028%num g65030 g65017 in
 let g64991:=choose s 65014%num g65018 g65017 in
 let g65006:=choose s 65008%num Offset g64991 in
 let g64992:=choose s 65004%num g65006 g64991 in
 let g64965:=choose s 64988%num g64992 g64991 in
 let g64980:=choose s 64982%num Offset g64965 in
 let g64966:=choose s 64978%num g64980 g64965 in
 let g64939:=choose s 64962%num g64966 g64965 in
 let g64954:=choose s 64956%num Offset g64939 in
 let g64940:=choose s 64952%num g64954 g64939 in
 let g64913:=choose s 64936%num g64940 g64939 in
 let g64928:=choose s 64930%num Offset g64913 in
 let g64914:=choose s 64926%num g64928 g64913 in
 let g64887:=choose s 64910%num g64914 g64913 in
 let g64902:=choose s 64904%num Offset g64887 in
 let g64888:=choose s 64900%num g64902 g64887 in
 let g56273:=choose s 64884%num g64888 g64887 in
 let g56258:=choose s 56275%num Offset g56273 in
 let g56239:=choose s 56254%num Offset g56258 in
 let g56223:=choose s 56241%num Jump g56239 in
 let g56161:=choose s 56219%num Call g56223 in
 let g56162:=choose s 56178%num Offset g56161 in
 let g56104:=choose s 56163%num g56162 g56161 in
 let g56105:=choose s 56121%num Offset g56104 in
 let g45342:=choose s 56106%num g56105 g56104 in
 g45342.
Lemma bare s:code (base s)=None.
Proof.
 have Hg65261:=regular s 65265%num Offset Here Logic.eq_refl Logic.eq_refl.
 have Hg65109:=regular s 65191%num _ Here Hg65261 Logic.eq_refl.
 have Hg65110:=regular s 65116%num Indirect _ Logic.eq_refl Hg65109.
 have Hg65017:=regular s 65038%num _ _ Hg65110 Hg65109.
 have Hg65030:=regular s 65032%num Offset _ Logic.eq_refl Hg65017.
 have Hg65018:=regular s 65028%num _ _ Hg65030 Hg65017.
 have Hg64991:=regular s 65014%num _ _ Hg65018 Hg65017.
 have Hg65006:=regular s 65008%num Offset _ Logic.eq_refl Hg64991.
 have Hg64992:=regular s 65004%num _ _ Hg65006 Hg64991.
 have Hg64965:=regular s 64988%num _ _ Hg64992 Hg64991.
 have Hg64980:=regular s 64982%num Offset _ Logic.eq_refl Hg64965.
 have Hg64966:=regular s 64978%num _ _ Hg64980 Hg64965.
 have Hg64939:=regular s 64962%num _ _ Hg64966 Hg64965.
 have Hg64954:=regular s 64956%num Offset _ Logic.eq_refl Hg64939.
 have Hg64940:=regular s 64952%num _ _ Hg64954 Hg64939.
 have Hg64913:=regular s 64936%num _ _ Hg64940 Hg64939.
 have Hg64928:=regular s 64930%num Offset _ Logic.eq_refl Hg64913.
 have Hg64914:=regular s 64926%num _ _ Hg64928 Hg64913.
 have Hg64887:=regular s 64910%num _ _ Hg64914 Hg64913.
 have Hg64902:=regular s 64904%num Offset _ Logic.eq_refl Hg64887.
 have Hg64888:=regular s 64900%num _ _ Hg64902 Hg64887.
 have Hg56273:=regular s 64884%num _ _ Hg64888 Hg64887.
 have Hg56258:=regular s 56275%num Offset _ Logic.eq_refl Hg56273.
 have Hg56239:=regular s 56254%num Offset _ Logic.eq_refl Hg56258.
 have Hg56223:=regular s 56241%num Jump _ Logic.eq_refl Hg56239.
 have Hg56161:=regular s 56219%num Call _ Logic.eq_refl Hg56223.
 have Hg56162:=regular s 56178%num Offset _ Logic.eq_refl Hg56161.
 have Hg56104:=regular s 56163%num _ _ Hg56162 Hg56161.
 have Hg56105:=regular s 56121%num Offset _ Logic.eq_refl Hg56104.
 have Hg45342:=regular s 56106%num _ _ Hg56105 Hg56104.
 exact Hg45342.
Qed.
Lemma classification {choices phase states sample final}
 (u:edge_view choices phase states sample final):
 code (CSRPortPCDestination.CSRPortPCDestination.route (lane_store u))=
 (if machine (lane_store u) then Some false
  else if supervisor (lane_store u) then Some true else None).
Proof.
 have [M S0]:=CSRPortReturnTest.CSRPortReturnTest.commands (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u).
 exact (last_four (lane_store u) (base (lane_store u)) _ _ M S0 (bare (lane_store u))).
Qed.
Lemma packet {choices phase states sample final} (u:edge_view choices phase states sample final) x:
 CSRPortCommandAlignment.CSRPortCommandAlignment.instruction x (lane_store u) ->
 forall super, code (CSRPortPCDestination.CSRPortPCDestination.route (lane_store u))=Some super ->PCXRetControl.packet x super.
Proof.
 move=> Source super. rewrite (classification u).
 unfold CSRPortCommandAlignment.CSRPortCommandAlignment.instruction in Source.
 case:(machine (lane_store u)) in Source |- *.
 - by move=> [<-].
 case:(supervisor (lane_store u)) in Source |- *;last by [].
 by move=> [<-].
Qed.
End PCCommandClass.

From NutFixed Require Import CSRPortCommandFilter CSRPortCommandEX CSRPortCommandCommit
 CSRPortCompactBreak CSRPortCommandTable CSRPortFetchPage CSRPortCommitReady CSRPortOpcode
 CSRPortPrivilege CSRPortReturnActive CSRPortReturnNodes CSRPortGateWords CSRPortEventClear
 CSRPortSystemActive CSRPortEventPacket CSRPortEventQueueRead.
Module PCNoReturn.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortIFUFlags.CSRPortIFUFlags CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket CSRPortSystemActive.CSRPortSystemActive
 EventPortVector.EventPortVector CSRPortReturnActive.CSRPortReturnActive
 CSRPortEventTrace.CSRPortEventTrace CSRPortCommandTable.CSRPortCommandTable.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition reserved x:=
 CSRPortOpcode.CSRPortOpcode.instruction (Store.acc 76035%num x)=bits32 Call ->
 Store.acc 76658%num x<>[::false;true].
Lemma drive {choices phase previous sample states}
 (v:edge_view choices phase previous sample states):
 let x:=lane_store v in is_zero (Store.acc 78459%num x)=false ->ready x=true.
Proof.
 move=> x. rewrite /x (g78459 v) /hit.
 case A:(lsb (Store.acc 76041%num (lane_store v)));last by [].
 case B:(lsb (Store.acc 78460%num (lane_store v)));last by [].
 move=> _. have Valid:=used _ A. have Match:=used _ B.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Q:Store.acc 75992%num (lane_store v)=[::false] :=
  f_equal (fun g:bits*bits*bits=>g.2) (CSRPortGateWords.CSRPortGateWords.actual Snap).
 rewrite /ready /active Valid Q.
 rewrite -(e78896 v) in Match.
 unfold lane_store in Match |- *.
 rewrite (CSRPortReturnNodes.CSRPortReturnNodes.n78896 Snap) in Match.
 by rewrite /CSRPortDecode.CSRPortDecode.testR Match.
Qed.
Lemma clear_bit bits0 :foldr orb false bits0=false ->
 forall b:bool, List.In b bits0 -> b=false.
Proof.
 elim:bits0=>[|a l IH];first by move=> _ b [].
 move=> Low b [<-|Mem].
 - exact (proj1 (proj1 (Bool.orb_false_iff _ _) Low)).
 exact (IH (proj2 (proj1 (Bool.orb_false_iff _ _) Low)) b Mem).
Qed.
Lemma no_sys x d:
 raised (CSRPortEventRequests.CSRPortEventRequests.signals x d)=false ->
 breakpoint x=false /\ ecall x 1 0=false /\ ecall x 1 1=false /\ ecall x 2 3=false.
Proof.
 move=> Low. have Off:=clear_bit (vector (CSRPortEventRequests.CSRPortEventRequests.signals x d)) Low.
 split;first exact (Off _ ltac:(do 3 right;by left)).
 split;first exact (Off _ ltac:(do 8 right;by left)).
 split;first exact (Off _ ltac:(do 9 right;by left)).
 exact (Off _ ltac:(do 11 right;by left)).
Qed.
Lemma no_call x: size (Store.acc 76658%num x)= 2 ->
 Store.acc 76658%num x<>[::false;true] ->
 ready x=true -> Store.acc 78898%num x=from_nat 12 0 ->
 ecall x 1 0=false -> ecall x 1 1=false -> ecall x 2 3=false -> False.
Proof.
 move=> Width Mode On Adr.
 rewrite /ecall /mode /selects On Adr.
 move:Width Mode. case:(Store.acc 76658%num x)=>[|a [|b [|c l]]] //.
 by destruct a,b;vm_compute;intros;congruence.
Qed.
Section Logged.
Context {choices prev p0 p1 p2 i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem off init start prefix past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start prefix prev past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] prev i0 false=Some s0 ->
 CSRPortEventRequests.CSRPortEventRequests.checked x y (origin past) ->
 active y 11610%num=true ->active y 19315%num=false ->
 CSRPortPCDestination.CSRPortPCDestination.route y=CSRPortPCDestination.CSRPortPCDestination.Here ->
 raised (CSRPortEventRequests.CSRPortEventRequests.signals x (origin past))=false ->
 reserved x ->is_zero (Store.acc 78459%num x)=true.
Proof.
 move=> Init Log EX [Flags Async] Live Low Here Empty Safe.
 case Started:(is_zero (Store.acc 78459%num x));first by [].
 have Ready:=drive v Started.
 have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Log.
 have Width:=CSRPortPrivilege.CSRPortPrivilege.width_at _ _ _ _ Init _ _ _ _ v Trace.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have [NoBreak [NoPage NoIllegal]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet SU Low.
 have [_ [Access [Ill [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags Live.
 have Err:=Ill (conj NoBreak NoPage).
 rewrite NoIllegal in Err.
 have Legal:=proj2 (proj1 (Bool.orb_false_iff _ _) Err).
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Valid:active x 75994%num=true by rewrite /active On.
 have [Quiet _]:=Async Valid.
 have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
 { move:Quiet Access Page. case:(origin past)=>[[pkt p]|];last by [].
   move=> Quiet Access Page. split;first by rewrite Quiet.
   exact (conj Access (Logic.eq_trans Page NoPage)). }
 have [M S0]:=CSRPortCommandCommit.CSRPortCommandCommit.tags SU Live NoIllegal.
 have Eq:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u Live NoPage.
 have Same:low 32 (Store.acc 19145%num y)=
   CSRPortOpcode.CSRPortOpcode.instruction (Store.acc 76035%num x).
 { rewrite Eq /CSRPortOpcode.CSRPortOpcode.instruction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact (low_low _ (leqnn 32)). }
 rewrite Same in M. rewrite Same in S0.
 have [One|Compact]:=CSRPortCommandFilter.CSRPortCommandFilter.candidates _ _ _ _ _ _ _ Init A Ready Clear Legal.
 - have [c [Full Code]]:=One.
   have [Enable Flush]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Live.
   have Actual:=CSRPortCommandEX.CSRPortCommandEX.function_code _ _ _ _ _ _ _ c Init A Full Code Clear Enable Flush.
   have Addr:=proj2 (proj2 Actual).
   have [BreakOff [U [S1 M1]]]:=no_sys _ _ Empty.
   have Class:=PCCommandClass.classification u.
   rewrite Here in Class.
   unfold lane_store in Class. rewrite M S0 Code in Class.
   destruct c.
   + exact (False_rect _ (no_call _ Width (Safe Code) Ready Addr U S1 M1)).
   + by rewrite /breakpoint /selects Ready Addr in BreakOff.
   + vm_compute in Class;discriminate Class.
   + vm_compute in Class;discriminate Class.
   + discriminate Full.
 have Ref:low 16 (Store.acc 19145%num y)=CSRPortCompactBreak.CSRPortCompactBreak.code.
 { rewrite Eq. exact Compact. }
 have Raised:=CSRPortCompactBreak.CSRPortCompactBreak.active_break SU Live Ref.
 by rewrite NoBreak in Raised.
Qed.
End Logged.
End PCNoReturn.

From NutFixed Require Import CSRPortAlignHistory CSRPortTvalPrior CSRPortOffsetSelect CSRPortIFUReadyEven.
Module PCFallThrough.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCPattern.CSRPortPCPattern
 CSRPortPCSlot.CSRPortPCSlot CSRPortPCDecisionGate CSRPortIFUActualChoice.CSRPortIFUActualChoice.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition branch z:=if row z is Some f then CSRPortPCPatternKind.CSRPortPCPatternKind.branch f else false.
Definition direction x:=
 if flag x 76119%num && flag x 80852%num then
   ~~flag x 80788%num && flag x 80819%num=true
 else lsb (Store.acc 76079%num x)=false.
Lemma keep z c p q:p<>Here ->choose z c p q=Here ->q=Here.
Proof. rewrite /choose. move=> Bad. case:(is_zero _);first by []. by move=> P;case:(Bad P). Qed.
Lemma front z d e k:
 choose z d (choose z e Offset k) k=Here ->
 k=Here /\ (CSRPortData.CSRPortData.active z d=true ->is_zero (Store.acc e z)=true).
Proof.
 rewrite /choose /CSRPortData.CSRPortData.active.
 case:(is_zero (Store.acc d z));first by move=> E;split;[exact E|discriminate].
 case:(is_zero (Store.acc e z));last discriminate.
 by move=> E;split.
Qed.
Lemma wide z d e a k:
 (CSRPortData.CSRPortData.active z d=true ->CSRPortData.CSRPortData.active z e=true ->
   CSRPortData.CSRPortData.active z a=true) ->
 choose z d (choose z e (choose z a Offset k) k) k=Here ->
 k=Here /\ (CSRPortData.CSRPortData.active z d=true ->is_zero (Store.acc e z)=true).
Proof.
 rewrite /CSRPortData.CSRPortData.active /choose.
 case:(is_zero (Store.acc d z));first by move=> _ E;split;[exact E|discriminate].
 case:(is_zero (Store.acc e z));first by move=> _ E;split.
 case:(is_zero (Store.acc a z)).
 - move=> P. have Bad:=P Logic.eq_refl Logic.eq_refl. discriminate Bad.
 by move=> _ Bad;discriminate Bad.
Qed.
Lemma tail z base:PCCommandClass.tail z base=Here ->base=Here.
Proof.
 rewrite /PCCommandClass.tail /choose.
 by case:(is_zero (Store.acc 45115%num z));case:(is_zero (Store.acc 45128%num z));
 case:(is_zero (Store.acc 45344%num z));case:(is_zero (Store.acc 45354%num z)).
Qed.
Lemma skipped z f:CSRPortTvalPrior.CSRPortTvalPrior.aligned z ->
 row z=Some f ->CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 CSRPortPCDestination.CSRPortPCDestination.route z=Here ->is_zero (Store.acc (cmp_id f) z)=true.
Proof.
 move=> [_ [_ [A [B [D [E [F G]]]]]]] Row Flag Root.
 have Hit:=hit_row _ _ Row.
 pose g65261:=choose z 65265%num Offset Here.
 pose g65109:=choose z 65191%num g65261 Here.
 pose g65110:=choose z 65116%num Indirect g65109.
 pose g65017:=choose z 65038%num g65110 g65109.
 pose g65030:=choose z 65032%num Offset g65017.
 pose g65018:=choose z 65028%num g65030 g65017.
 pose g64991:=choose z 65014%num g65018 g65017.
 pose g65006:=choose z 65008%num Offset g64991.
 pose g64992:=choose z 65004%num g65006 g64991.
 pose g64965:=choose z 64988%num g64992 g64991.
 pose g64980:=choose z 64982%num Offset g64965.
 pose g64966:=choose z 64978%num g64980 g64965.
 pose g64939:=choose z 64962%num g64966 g64965.
 pose g64954:=choose z 64956%num Offset g64939.
 pose g64940:=choose z 64952%num g64954 g64939.
 pose g64913:=choose z 64936%num g64940 g64939.
 pose g64928:=choose z 64930%num Offset g64913.
 pose g64914:=choose z 64926%num g64928 g64913.
 pose g64887:=choose z 64910%num g64914 g64913.
 pose g64902:=choose z 64904%num Offset g64887.
 pose g64888:=choose z 64900%num g64902 g64887.
 pose g56273:=choose z 64884%num g64888 g64887.
 pose g56258:=choose z 56275%num Offset g56273.
 pose g56239:=choose z 56254%num Offset g56258.
 pose g56223:=choose z 56241%num Jump g56239.
 pose g56161:=choose z 56219%num Call g56223.
 pose g56162:=choose z 56178%num Offset g56161.
 pose g56104:=choose z 56163%num g56162 g56161.
 pose g56105:=choose z 56121%num Offset g56104.
 pose g45342:=choose z 56106%num g56105 g56104.
 have Base:=tail z g45342 Root.
 have [Q56104 BNEZ0]:=front z 56106%num 56121%num g56104 Base.
 have [Q56161 BEQZ0]:=front z 56163%num 56178%num g56161 Q56104.
 have Q56223:=keep z 56219%num Call g56223 ltac:(discriminate) Q56161.
 have Q56239:=keep z 56241%num Jump g56239 ltac:(discriminate) Q56223.
 have Q56258:=keep z 56254%num Offset g56258 ltac:(discriminate) Q56239.
 have Q56273:=keep z 56275%num Offset g56273 ltac:(discriminate) Q56258.
 have [Q64887 BGEU0]:=wide z 64884%num 64900%num 64904%num g64887 G Q56273.
 have [Q64913 BLTU0]:=wide z 64910%num 64926%num 64930%num g64913 F Q64887.
 have [Q64939 BGE0]:=wide z 64936%num 64952%num 64956%num g64939 E Q64913.
 have [Q64965 BLT0]:=wide z 64962%num 64978%num 64982%num g64965 D Q64939.
 have [Q64991 BNE0]:=wide z 64988%num 65004%num 65008%num g64991 B Q64965.
 have [Q65017 BEQ0]:=wide z 65014%num 65028%num 65032%num g65017 A Q64991.

 destruct f;try discriminate Flag.
 - exact (BEQ0 Hit).
 - exact (BNE0 Hit).
 - exact (BLT0 Hit).
 - exact (BGE0 Hit).
 - exact (BLTU0 Hit).
 - exact (BGEU0 Hit).
 - exact (BEQZ0 Hit).
 exact (BNEZ0 Hit).
Qed.
Lemma matched {choices phase states sample final} (u:edge_view choices phase states sample final):
 CSRPortData.CSRPortData.active (lane_store u) 11610%num=true ->
 lsb (Store.acc 19147%num (lane_store u))=false ->
 CSRPortAlignHistory.CSRPortAlignHistory.matched (lane_store u).
Proof.
 move=> Live PC. have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.

 split;first (move=> X; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 65191%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 65014%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64988%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64962%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64936%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64910%num ltac:(vm_compute;reflexivity) Live X)))).
 move=> X _. exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64884%num ltac:(vm_compute;reflexivity) Live X))).

Qed.
Lemma low_arm x:
 Store.acc 76119%num x=[::true] -> Store.acc 80852%num x=[::true] ->
 Store.acc 80819%num x=[::true] -> Store.acc 80788%num x=[::false] ->
 direction x.
Proof.
 move=> Arm Br Positive Negative.
 rewrite /direction /CSRPortIFUActualChoice.CSRPortIFUActualChoice.flag Arm Br Positive Negative.
 reflexivity.
Qed.
Theorem fall old (Valid:RFJoint.proved old) {choices p0 p1 p2 prev i0 s0 i1 s1 i2 final}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 final) init start xs past:
 let x:=lane_store v in let z:=lane_store u in
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (z::lane_store w::x::past) ->
 RFJointCycle.all_before old (lane_store w::x::past) ->
 CSRPortPCPulse.CSRPortPCPulse.fires (lane_store w)=true ->
 is_zero (Store.acc 11610%num z)=false ->is_zero (Store.acc 75730%num z)=false ->
 is_zero (Store.acc 77895%num x)=true ->
 CSRPortTvalPrior.CSRPortTvalPrior.aligned z ->
 CSRPortPCDestination.CSRPortPCDestination.route z=Here ->branch z=true ->
 is_zero (Store.acc 78459%num x)=true /\ direction x.
Proof.
 move=> x z Init Log Earlier Fire Live Fetch Clear Aligned Route.
 rewrite /branch. case Row:(row z)=>[f|];last by [].
 move=> Kind.
 have Class:CSRPortPCTagHistory.kind z true.
 { rewrite /CSRPortPCTagHistory.kind Route. split;first exact Fetch.
   exists f. exact (conj Row Kind). }
 have [Unit0 [[Lo [Hi _]] Gate]]:=CSRPortPCTagHistory.tagged _ _ _ _ _ _ _ _ _ true Init Log Live Clear Fire Class.
 have [Valid0 Kill]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u (negbT Live).
 have Inputs:=CSRPortPCDecisionIssue.issue _ _ _ _ _ _ _ _ _ f Init Log Live Unit0 Fire Fetch Row Kind.
 have [Lhs Rhs]:=CSRPortPCDecisionRead.aligns old Valid _ _ _ _ _ _ _ _ _ f Init Log Earlier Live Fire Inputs.
 have Seen:=CSRPortPCDecisionReference.not_taken u f Kind (skipped z f Aligned Row Kind Route).
 have Drop:CSRPortPCTagHistory.decision x z=false.
 { rewrite /CSRPortPCTagHistory.decision /CSRPortPCTagHistory.selector Row -Lhs -Rhs. exact Seen. }
 have [Cond IsBranch]:=CSRPortIFUJumpGate.CSRPortIFUJumpGate.tags v false true Lo Hi.
 have [_ [Alu [_ Ret]]]:=CSRPortIFUExecUnit.CSRPortIFUExecUnit.dispatch v Unit0 Valid0 Kill.
 have GateResult:=Gate Logic.eq_refl.
 change (Store.acc 80788%num x=[::CSRPortPCTagHistory.decision x z]) in GateResult.
 have NoJump:Store.acc 80788%num x=[::false].
 { exact (Logic.eq_trans GateResult (f_equal (fun b:bool=>[::b]) Drop)). }
 exact (conj (f_equal is_zero Ret) (low_arm x Alu IsBranch Cond NoJump)).
Qed.
End PCFallThrough.

From NutProof Require Import DecoderMaskProjection.
From NutFixed Require Import CSRPortPriority CSRPortDecoderTable CSRPortInverseOverride CSRPortDecoderOverride.
Module PCOpInverse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPriority.CSRPortPriority.

Definition entry f:=(CSRPortPCPattern.CSRPortPCPattern.padded (CSRPortPCPattern.CSRPortPCPattern.test_bits f),
 CSRPortPCPattern.CSRPortPCPattern.padded (CSRPortPCPattern.CSRPortPCPattern.value_bits f)).
Definition indirect:=(CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.test_bits,
 CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.value_bits).
Definition compact b:=(CSRPortPCCompactReg.CSRPortPCCompactReg.padded CSRPortPCCompactReg.CSRPortPCCompactReg.test_bits,
 CSRPortPCCompactReg.CSRPortPCCompactReg.padded (CSRPortPCCompactReg.CSRPortPCCompactReg.value_bits b)).
Definition regular:= [::CSRPortPCPattern.CSRPortPCPattern.BEQ;CSRPortPCPattern.CSRPortPCPattern.BNE;CSRPortPCPattern.CSRPortPCPattern.BLT;CSRPortPCPattern.CSRPortPCPattern.BGE;CSRPortPCPattern.CSRPortPCPattern.BLTU;CSRPortPCPattern.CSRPortPCPattern.BGEU;CSRPortPCPattern.CSRPortPCPattern.JAL;CSRPortPCPattern.CSRPortPCPattern.BEQZ;CSRPortPCPattern.CSRPortPCPattern.BNEZ;CSRPortPCPattern.CSRPortPCPattern.CJ].
Definition tags:=[::indirect;compact true;compact false]++List.map entry regular.
Definition decoded word:=exists k,List.In k tags /\ k.2=low 32 (andB (low 32 word) k.1).
Definition leaf_ok r:=bounded r &&
 has (fun k:bits*bits=> (low 32 (padded 64 (mask r))==k.1) &&
  (low 32 (padded 64 (tag r))==k.2) && (low 32 k.1==k.1)) tags.
Lemma raised n x k: nth false (low n x) k=true -> nth false x k=true.
Proof.
 elim:n x k=>[|n IH] x k;first by rewrite low0 nth_nil.
 case:x=>[|b x].
 - rewrite low_nil /zeros nth_nseq. by case:(k<n.+1).
 rewrite low_cons. case:k=>[|k];first by []. exact (IH x k).
Qed.
Lemma extend_bit d x k:nth false (zext d x) k=true -> nth false x k=true.
Proof.
 rewrite /zext nth_cat. case:(k<size x);first by [].
 rewrite /zeros nth_nseq. by case:(k-size x<d).
Qed.
Definition extend n m x := low n (zext (n-m) x).
Definition wins u (n:nat) f := (low 3 u == zeros 3) && nth false f 4.
Fixpoint checked a b us fs :=
 match us,fs with
 | [::],[::] =>
   let n:=width b [::] in
   (condition a == condition b) && (width a [::] == 3) &&
   ~~wins (low 3 (padded 3 (left a))) n (low n (padded n (left b))) &&
   ~~wins (low 3 (padded 3 (right a))) n (low n (padded n (right b)))
 | u::tail, f::rest =>
   let n:=width b fs in let m:=width b rest in
   (test u == test f) && (width a us == 3) && (width a tail == 3) &&
   (extend n m (zeros m) == zeros n) &&
   (wins (low 3 (padded 3 (payload u))) n (low n (padded n (payload f))) ==> leaf_ok u) &&
   checked a b tail rest
 | _,_=>false
 end.
Section Runtime.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (s:Store.t) (te:TE.env) (src:VarOrder.T).
Hypothesis Word:TE.vtyp src te=Fuint 64.
Lemma bottom b : equations choices phase s te src b [::] ->
 Store.acc (final b) s =
 low (width b [::]) (if ~~is_zero (Store.acc (condition b) s)
   then padded (width b [::]) (left b) else padded (width b [::]) (right b)).
Proof.
 move=> H.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (H (final b)
   (@Emux VarOrder.T (ref (condition b)) (lit (left b)) (lit (right b))) ltac:(by left)) Logic.eq_refl.
 unfold ref,lit in E. rewrite value_mux value_ref !value_literal in E.
 cbn [L.type_of_fexpr] in E. rewrite fit_uint_low in E.
 rewrite E. unfold padded. cbn [width]. rewrite !maximum ?subnn ?zext0. reflexivity.
Qed.
Lemma recover a u tail :
 equations choices phase s te src a (u::tail) ->
 ~~is_zero (Store.acc (test u) s) -> leaf_ok u -> decoded (Store.acc src s).
Proof.
 move=> E Hit /andP[B Cases].
 have T:=tested choices phase s te src a Word u tail E B.
 have /hasP [k Mem /andP[/andP[/eqP Mask /eqP Eq] /eqP Long]]:=Cases. have Match:=eqP (Logic.eq_trans (Logic.eq_sym T) Hit).
 have Narrow:=f_equal (low 32) Match.
 rewrite (low_low _ (Logic.eq_refl true:32<=64)) DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Eq in Narrow.

 have In:List.In k tags.
 { move:Mem. generalize tags. elim=>[|a0 xs IH] //=.
   rewrite inE. move/orP=>[/eqP ->|M];[by left|right;exact (IH M)]. }
 exists k. split;first exact In. by rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ (leqnn 32)) Long.
Qed.
Theorem reverse a b us fs :
 equations choices phase s te src a us ->
 equations choices phase s te src b fs ->
 checked a b us fs ->
 wins (Store.acc (root a us) s) (width b fs) (Store.acc (root b fs) s) ->
 decoded (Store.acc src s).
Proof.
 elim:us fs=>[|u tail IH] [|f rest'] U F //.
 - move/andP=>[/andP[/andP[/eqP P /eqP Q] A] B].
   cbn [root]. rewrite (bottom a U) (bottom b F) -P Q.
   case:(~~ is_zero (Store.acc (condition a) s));[by rewrite (negbTE A)|by rewrite (negbTE B)].
 - move/andP=>[/andP[/andP[/andP[/andP[/eqP Test /eqP W] /eqP Len] /eqP Z] /implyP Pack] OK].
   have A:=select choices phase s te src a u tail U.
   have B:=select choices phase s te src b f rest' F.
   rewrite W Len subnn zext0 in A. rewrite -Test in B.
   cbn [root]. rewrite A B. case Hit:(~~is_zero (Store.acc (test u) s)).
   + move=> H. exact (recover a u tail U Hit (Pack H)).
   + move/andP=>[/eqP Unit NZ].
     apply (IH rest' (CSRPortPriority.CSRPortPriority.rest choices phase s te src a _ _ U)
       (CSRPortPriority.CSRPortPriority.rest choices phase s te src b _ _ F) OK).
     apply/andP. split.
     * apply/eqP. by rewrite (low_low _ (leqnn 3)) in Unit.
     * exact (extend_bit _ _ _ (raised _ _ _ NZ)).
Qed.
End Runtime.
End PCOpInverse.

Module PCOpTable.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable.
Lemma pair p : PCOpInverse.checked
 (bottom p FU) (bottom p Function) (program p FU) (program p Function).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma width7 p : width (bottom p Function) (program p Function) = 7.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma unit_at p : root (bottom p FU) (program p FU) = CSRPortDecoderOverride.CSRPortDecoderOverride.ubase p.
Proof. by destruct p. Qed.
Lemma function_at p : root (bottom p Function) (program p Function) = CSRPortDecoderOverride.CSRPortDecoderOverride.fbase p.
Proof. by destruct p. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp program bottom.
Theorem invert {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 let s:=C.current_values state in
 low 3 (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.ubase p) s) = zeros 3 ->
 nth false (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.fbase p) s) 4=true ->
 PCOpInverse.decoded (Store.acc (src p) s).
Proof.
 move=> s U F.
 have E k:equations choices phase s te (src p) (bottom p k) (program p k).
 { move=> d e M. exact (S.nodes snap _ _ (member _ _ _ M)). }
 apply (PCOpInverse.reverse choices phase s te (src p)
   (wire snap _ _ (wires p)) _ _ _ _ (E FU) (E Function) (pair p)).
 rewrite /PCOpInverse.wins unit_at function_at U eqxx.
 exact F.
Qed.
End PCOpTable.

Module PCRemapBit.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins FixedCSRCommon.FixedCSRCommon RFJointJumpLink.
Import CSRPortPCRemap.CSRPortPCRemap.
Lemma projected (a b c:bool):all (fun n=>CSRPortPCRemap.CSRPortPCRemap.result n a b c &&
 (nth false (from_nat 7 (target n a b c)) 4==nth false (from_nat 7 n) 4)) (iota 0 128).
Proof. destruct a,b,c;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary V.check_value_target V.run_value_flow.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem bit_four:
 TE.vtyp 85420%num te=Fuint 7 ->
 size (Store.acc 85420%num s)=7 ->
 nth false (Store.acc 85458%num s) 4=nth false (Store.acc 85420%num s) 4.
Proof.
 move=> Ty Size.
 pose n:=to_nat (Store.acc 85420%num s).
 have Bnd:=to_nat_bounded (Store.acc 85420%num s). rewrite Size in Bnd.
 have Good:n \in iota 0 128 by rewrite mem_iota;exact Bnd.
 have Actual:=from_nat_to_nat (Store.acc 85420%num s). rewrite Size in Actual.
 have Raw:Store.acc 85420%num s=from_nat 7 n:=Logic.eq_sym Actual.
 have Ta:=RFJointRegisterLinkTypes.typed snap 85474%num (Fuint 1) ltac:(by left).
 have [Ya [worda [_ Ea]]]:=S.nodes snap _ _ (find_member _ m85474).
 have Wa:size (Store.acc 85474%num s)= 1 by rewrite Ea -Ya Ta T.fit_uint_low size_low.
 have [a Aa]:=bit _ Wa.
 have Tb:=RFJointRegisterLinkTypes.typed snap 85468%num (Fuint 1) ltac:(by right;left).
 have [Yb [wordb [_ Eb]]]:=S.nodes snap _ _ (find_member _ m85468).
 have Wb:size (Store.acc 85468%num s)= 1 by rewrite Eb -Yb Tb T.fit_uint_low size_low.
 have [b Ab]:=bit _ Wb.
 have Tc:=RFJointRegisterLinkTypes.typed snap 85464%num (Fuint 1) ltac:(by right;right;left).
 have [Yc [wordc [_ Ec]]]:=S.nodes snap _ _ (find_member _ m85464).
 have Wc:size (Store.acc 85464%num s)= 1 by rewrite Ec -Yc Tc T.fit_uint_low size_low.
 have [c Ac]:=bit _ Wc.
 have Facts:V.frontier_facts te s (seed n a b c).
 { constructor;first exact (conj Ty Raw). constructor;first exact (conj Ta Aa).
   constructor;first exact (conj Tb Ab). constructor;first exact (conj Tc Ac). constructor. }
 have Eq:=equations snap _ RFJointJumpLink.checked.
 have /andP [H /eqP B]:=allP (projected a b c) n Good.
 have R:=V.checked_value_target_sound (seed n a b c) RFJointJumpLink.nodes 85458%num
   (from_nat 7 (target n a b c)) choices phase [::] te s Facts Eq H.
 by rewrite R Raw B.
Qed.
End Run.
End PCRemapBit.

Module PCSelectedOp.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.

Import CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
Theorem classified p : p=true ->
 C.fit (Fuint 3) (decoded FunctionalUnit p s) = zeros 3 ->
 nth false (C.fit (Fuint 7) (decoded Op p s)) 4 = true ->
 PCOpInverse.decoded (Store.acc (word p) s).
Proof.
 move=> First OpUnit Nonzero.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0,E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E0,E1,E2,E3,E4.
 rewrite TU in T1 E1. rewrite TF in T2 E2. rewrite TK in E0.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 have Unit:Store.acc (unit p) s = zeros 3.
 { rewrite (unit_value snap) in OpUnit.
   change (C.fit (Fuint 3) (C.fit (Fuint 3) (Store.acc (unit p) s)) = zeros 3) in OpUnit.
   rewrite E1 !fitted_twice in OpUnit. exact (Logic.eq_trans E1 OpUnit). }
 have Sync:is_zero (Store.acc (uctl p) s)=true.
 { case Flag:(is_zero (Store.acc (uctl p) s));first reflexivity.
   by rewrite E1 Flag in Unit. }
 have Base:low 3 (Store.acc (ubase p) s)=zeros 3.
 { rewrite E1 Sync zext0 fit_uint_low in Unit. exact Unit. }
 have Normal:is_zero (Store.acc (fctl p) s)=true.
 { change (is_zero (Store.acc (NutFixed.CSRPortDecoderFault.CSRPortDecoderFault.fflag p) s)=true).
   rewrite -(CSRPortInverseOverride.CSRPortInverseOverride.twins snap p). exact Sync. }
 rewrite (function_value snap) E4 !zext0 !fitted_twice fit_uint_low in Nonzero.
 have Nth:nth false (Store.acc (tmp p) s) 4=true.
 { case R:(is_zero (Store.acc (alu p) s)) in Nonzero.
   - exact (PCOpInverse.raised _ _ _ Nonzero).
   have Len:size (Store.acc (tmp p) s)=7 by rewrite E2 fit_uint_low size_low.
   subst p.
   have High:nth false (Store.acc 85458%num s) 4=true:=PCOpInverse.raised _ _ _ Nonzero.
   by rewrite (PCRemapBit.bit_four snap T2 Len) in High. }
 rewrite E2 Normal in Nth.
 change (nth false (C.fit (Fuint 7) (zext 0 (Store.acc (fbase p) s))) 4=true) in Nth.
 rewrite zext0 fit_uint_low in Nth.
 exact (PCOpTable.invert snap p Base (PCOpInverse.raised _ _ _ Nth)).
Qed.
End Runtime.
End PCSelectedOp.

From NutFixed Require Import RFPortJointNoWriter RFPortJointReadTree.
Module PCCompactPresent.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 DecoderMaskSemantics.DecoderMaskSemantics RFJointSignature ForwardNodes.ForwardNodes
 CSRPortPCCompactReg.CSRPortPCCompactReg.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem impossible f:
 (PCOpInverse.compact f).2=low 32 (andB (Store.acc 19145%num s) (PCOpInverse.compact f).1) ->
 extract 11 7 (Store.acc 19145%num s)<>zeros 5 ->
 is_zero (Store.acc (port f) s)=true -> False.
Proof.
 move=> Match NZ Empty.
 change (padded (value_bits f)=low 32 (andB (Store.acc 19145%num s) (padded test_bits))) in Match.
 have Em:=nodes snap _ _ (find_member _ (band f)).
 have Ec:=nodes snap _ _ (find_member _ (comp f)).
 have Len:size (value_bits f)<=32 by destruct f;reflexivity.
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (Logic.eq_refl true:size test_bits<=32) Logic.eq_refl (NutFixed.RFPortJointReadWord.RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (wire_id f) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ Len Logic.eq_refl Size T Ec.
 rewrite V fit_uint_low in Eq.
 change (Store.acc (gate_id f) s=[::padded (value_bits f)==low 32 (andB (Store.acc 19145%num s) (padded test_bits))]) in Eq.
 rewrite Match eqxx in Eq.
 have [A [B L0]]:=RFJointBits.raw snap (pos f) 19145%num 11 7 (field f).
 have [D W]:=node_legacy _ _ _ _ _ _ _ (nodes snap _ _ (find_member _ (test f))) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn [L.type_of_fexpr ref lit] in W.
 rewrite A B in W.
 have Nonzero:Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.valid f) s=[::true].
 { apply RFJointReadTree.asserted;first by rewrite W fit_uint_low size_low.
   case P:(is_zero (Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.valid f) s));last reflexivity.
   exfalso. apply NZ. apply RFJointNoWriter.exactly;first exact L0.
   rewrite W in P. exact P. }
 have E:TE.vtyp (CSRPortPCCompactReg.CSRPortPCCompactReg.valid f) te=Fuint 1:=D.
 have H:TE.vtyp (gate_id f) te=Fuint 1:=proj1 Ec.
 have [_ Out]:=node_legacy _ _ _ _ _ _ _ (nodes snap _ _ (find_member _ (both f))) Logic.eq_refl.
 rewrite value_binary !value_ref in Out. cbn [L.type_of_fexpr ref lit] in Out. rewrite H E in Out.
 by rewrite Out Eq Nonzero in Empty.
Qed.
End Actual.
End PCCompactPresent.

From NutFixed Require Import CSRPortIFUCacheStateBits RFPortJointNoAGates.
Module PCNonTransfer.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCPattern.CSRPortPCPattern
 CSRPortPCSlot.CSRPortPCSlot CSRPortPCDecisionGate CSRPortIFUActualChoice.CSRPortIFUActualChoice
 PCFallThrough.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition compact_ok z:=
 forall b, (PCOpInverse.compact b).2=low 32 (andB (Store.acc 19145%num z) (PCOpInverse.compact b).1) ->
 extract 11 7 (Store.acc 19145%num z)<>zeros 5.
Definition absent z:=
 (forall f,is_zero (Store.acc (gate_id f) z)=true) /\
 is_zero (Store.acc 65038%num z)=true /\
 is_zero (Store.acc 56219%num z)=true /\
 is_zero (Store.acc 56241%num z)=true.
Lemma chosen z d a k p:p<>Here ->
 (CSRPortData.CSRPortData.active z d=true ->CSRPortData.CSRPortData.active z a=true) ->
 choose z d (choose z a p k) k=Here ->
 k=Here /\ is_zero (Store.acc d z)=true.
Proof.
 move=> Bad. rewrite /CSRPortData.CSRPortData.active /choose.
 case:(is_zero (Store.acc d z));first by move=> _ E;split.
 case:(is_zero (Store.acc a z)).
 - move=> P. have Q:=P Logic.eq_refl. discriminate Q.
 move=> _ P. exact (False_rect _ (Bad P)).
Qed.
Lemma absent_gate z:
 CSRPortTvalPrior.CSRPortTvalPrior.aligned z ->
 CSRPortPCDestination.CSRPortPCDestination.route z=Here ->PCFallThrough.branch z=false ->absent z.
Proof.
 move=> [JAL0 [JALR0 [A [B [D [E [F G]]]]]]] Root No.
 pose g65261:=choose z 65265%num Offset Here.
 pose g65109:=choose z 65191%num g65261 Here.
 pose g65110:=choose z 65116%num Indirect g65109.
 pose g65017:=choose z 65038%num g65110 g65109.
 pose g65030:=choose z 65032%num Offset g65017.
 pose g65018:=choose z 65028%num g65030 g65017.
 pose g64991:=choose z 65014%num g65018 g65017.
 pose g65006:=choose z 65008%num Offset g64991.
 pose g64992:=choose z 65004%num g65006 g64991.
 pose g64965:=choose z 64988%num g64992 g64991.
 pose g64980:=choose z 64982%num Offset g64965.
 pose g64966:=choose z 64978%num g64980 g64965.
 pose g64939:=choose z 64962%num g64966 g64965.
 pose g64954:=choose z 64956%num Offset g64939.
 pose g64940:=choose z 64952%num g64954 g64939.
 pose g64913:=choose z 64936%num g64940 g64939.
 pose g64928:=choose z 64930%num Offset g64913.
 pose g64914:=choose z 64926%num g64928 g64913.
 pose g64887:=choose z 64910%num g64914 g64913.
 pose g64902:=choose z 64904%num Offset g64887.
 pose g64888:=choose z 64900%num g64902 g64887.
 pose g56273:=choose z 64884%num g64888 g64887.
 pose g56258:=choose z 56275%num Offset g56273.
 pose g56239:=choose z 56254%num Offset g56258.
 pose g56223:=choose z 56241%num Jump g56239.
 pose g56161:=choose z 56219%num Call g56223.
 pose g56162:=choose z 56178%num Offset g56161.
 pose g56104:=choose z 56163%num g56162 g56161.
 pose g56105:=choose z 56121%num Offset g56104.
 pose g45342:=choose z 56106%num g56105 g56104.
 have Base:=tail z g45342 Root.
 have [Q56104 BNEZ0]:=front z 56106%num 56121%num g56104 Base.
 have [Q56161 BEQZ0]:=front z 56163%num 56178%num g56161 Q56104.
 have Q56223:=keep z 56219%num Call g56223 ltac:(discriminate) Q56161.
 have Q56239:=keep z 56241%num Jump g56239 ltac:(discriminate) Q56223.
 have Q56258:=keep z 56254%num Offset g56258 ltac:(discriminate) Q56239.
 have Q56273:=keep z 56275%num Offset g56273 ltac:(discriminate) Q56258.
 have [Q64887 BGEU0]:=wide z 64884%num 64900%num 64904%num g64887 G Q56273.
 have [Q64913 BLTU0]:=wide z 64910%num 64926%num 64930%num g64913 F Q64887.
 have [Q64939 BGE0]:=wide z 64936%num 64952%num 64956%num g64939 E Q64913.
 have [Q64965 BLT0]:=wide z 64962%num 64978%num 64982%num g64965 D Q64939.
 have [Q64991 BNE0]:=wide z 64988%num 65004%num 65008%num g64991 B Q64965.
 have [Q65017 BEQ0]:=wide z 65014%num 65028%num 65032%num g65017 A Q64991.

 have [H Ind]:=chosen z 65038%num 65116%num g65109 Indirect ltac:(discriminate) JALR0 Q65017.
 have [_ Jump0]:=chosen z 65191%num 65265%num Here Offset ltac:(discriminate) JAL0 H.
 have Short:is_zero (Store.acc 56275%num z)=true.
 { unfold g56258,choose in Q56258. by case:(is_zero _) in Q56258 |- *. }
 have Call0:is_zero (Store.acc 56219%num z)=true.
 { unfold g56161,choose in Q56161. by case:(is_zero _) in Q56161 |- *. }
 have Reg0:is_zero (Store.acc 56241%num z)=true.
 { unfold g56223,choose in Q56223. by case:(is_zero _) in Q56223 |- *. }
 split;last exact (conj Ind (conj Call0 Reg0)).
 rewrite /PCFallThrough.branch /NutFixed.CSRPortPCSlot.CSRPortPCSlot.row /CSRRead.enabled Jump0 Short in No.
 case N65014:(is_zero (Store.acc 65014%num z)) in No;last discriminate No.
 case N64988:(is_zero (Store.acc 64988%num z)) in No;last discriminate No.
 case N64962:(is_zero (Store.acc 64962%num z)) in No;last discriminate No.
 case N64936:(is_zero (Store.acc 64936%num z)) in No;last discriminate No.
 case N64910:(is_zero (Store.acc 64910%num z)) in No;last discriminate No.
 case N64884:(is_zero (Store.acc 64884%num z)) in No;last discriminate No.
 case N56163:(is_zero (Store.acc 56163%num z)) in No;last discriminate No.
 case N56106:(is_zero (Store.acc 56106%num z)) in No;last discriminate No.
 by move=> f;destruct f.
Qed.
Lemma contradiction {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let z:=C.current_values st in absent z -> compact_ok z ->
 forall word,Store.acc 19145%num z=low 32 word ->PCOpInverse.decoded word ->False.
Proof.
 move=> z [Ord [Ind [C0 R0]]] Short word Word [k [Mem OK]].
 rewrite -Word in OK.
 case:Mem=>[<-|[<-|[<-|Other]]] in OK.
 - have Q:=CSRPortPCIndirectHit.CSRPortPCIndirectHit.compare snap.
   change (CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.value_bits=
     low 32 (andB (Store.acc 19145%num z) (CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.test_bits))) in OK.
   unfold z in OK,Ind. rewrite OK eqxx in Q.
   change (Store.acc 65038%num (C.current_values st)=[::true]) in Q. by rewrite Q in Ind.
 - exact (PCCompactPresent.impossible snap true OK (Short true OK) C0).
 - exact (PCCompactPresent.impossible snap false OK (Short false OK) R0).
 change (List.In k (List.map PCOpInverse.entry PCOpInverse.regular)) in Other.
 apply List.in_map_iff in Other as [f [Same _]].
 subst k. have Match:=Ord f. unfold z in Match,OK.
 rewrite (CSRPortPCPattern.CSRPortPCPattern.compare snap f) in Match.
 change (padded (value_bits f)=low 32 (andB (Store.acc 19145%num (C.current_values st)) (padded (test_bits f)))) in OK.
 by rewrite OK eqxx in Match.
Qed.
End PCNonTransfer.

Module PCDecodeOrigin.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUActualChoice.CSRPortIFUActualChoice
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma fourth b:lsb (extract 4 4 b)=nth false b 4.
Proof.
 rewrite /extract /high size_low.
 change (lsb (drop 4 (low 5 b))=nth false b 4).
 by case:b=>[|a [|c [|d [|e [|f xs]]]]];rewrite ?low_cons.
Qed.
Lemma control {choices phase states sample final} (v:edge_view choices phase states sample final):
 let x:=lane_store v in Store.acc 8409%num x=[::true] ->Store.acc 8351%num x=[::false] ->
 flag x 76119%num && flag x 80852%num ->
 Store.acc 8367%num x=zeros 3 /\ nth false (Store.acc 8366%num x) 4=true.
Proof.
 move=> x Valid Kill /andP[ALU Jump].
 have [a [b [c U]]]:=CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.fit_three (Store.acc 7596%num x).
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Unit:Store.acc 8367%num x=[::a;b;c].
 { unfold x,lane_store in U |- *. by rewrite (path_value Snap _ _ _ _ RFJointNoAGates.p8367) U. }
 have [_ Guard]:=CSRPortIFUResolvedFU.CSRPortIFUResolvedFU.dispatch v a b c true false Unit Valid Kill.
 split.
 - unfold x in ALU,Unit |- *. rewrite /flag Guard in ALU. by rewrite Unit;destruct a,b,c.
 have [_ [T _]]:=RFJointBits.raw Snap 80852%num 76115%num 4 4 CSRPortIFUJumpGate.CSRPortIFUJumpGate.m80852.
 rewrite (path_value Snap _ _ _ _ CSRPortIFUJumpGate.CSRPortIFUJumpGate.p76115) in T.
 unfold x,lane_store in Jump |- *.
 rewrite /flag T fourth fit_uint_low in Jump. exact (PCOpInverse.raised _ _ _ Jump).
Qed.
Theorem marker {choices p0 p1 p2 prev i0 s0 i1 s1 i2 final}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 final) init start prefix past:
 let x:=lane_store v in let z:=lane_store u in
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start prefix prev past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] prev i0 false=Some s0 ->
 CSRPortPCPulse.CSRPortPCPulse.fires (lane_store w)=true ->
 is_zero (Store.acc 11610%num z)=false ->is_zero (Store.acc 75730%num z)=false ->
 PCNonTransfer.absent z -> PCNonTransfer.compact_ok z ->
 PCFallThrough.direction x <-> lsb (Store.acc 76079%num x)=false.
Proof.
 move=> x z Init Log EX Fire Live Fetch Absent Compact.
 rewrite /PCFallThrough.direction.
 case Test:(flag x 76119%num && flag x 80852%num);last by split.
 exfalso.
 have [Valid0 Kill]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u (negbT Live).
 have [Unit0 Op0]:=control v Valid0 Kill Test.
 have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry v w u Fire).
 have Old:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Log.
 subst pkt.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual v w u Snap _ _ _ _ _ _ Log Issued Push Index Live Fetch.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Index _ _ Log.
 have IE:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Log.
 have B:Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (Store.acc (output Op) issue):=
   IE CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 have Unit:Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue):=
   IE CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 rewrite B (Fields Op) in Op0. rewrite Unit (Fields FunctionalUnit) in Unit0.
 have Hit:=PCSelectedOp.classified Snap true Logic.eq_refl Unit0 Op0.
 exact (PCNonTransfer.contradiction (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Absent Compact _ Word Hit).
Qed.
End PCDecodeOrigin.

From NutProof Require Import DecoderMaskSemantics.
From NutFixed Require Import ForwardNodes CSRPortAtomInverse CSRPortInverse CSRPortActivity CSRPortCandidate
 CSRPortIFUFlags CSRPortGateWords CSRPortDecoderTable CSRPortDecoderPaths CSRPortDecoderOverride.
Module PCFenceWide.
Import ForwardNodes.ForwardNodes CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable
 DecoderMaskSemantics.DecoderMaskSemantics.
Definition full word:=low 2 word=ones 2.
Lemma matched word mask tag:
 low 2 mask=ones 2 ->low 2 tag=ones 2 ->
 tag=low 64 (andB word mask) ->full word.
Proof.
 move=> Mask Tag M.
 rewrite M (low_low _ (Logic.eq_refl true:2<=64))
  (CSRPortAtomInverse.CSRPortAtomInverse.keep 2 word mask Mask) in Tag. exact Tag.
Qed.
Lemma tag_low k:List.In k CSRPortInverse.CSRPortInverse.tags -> low 2 (from_nat 64 k)=ones 2.
Proof. case=> [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Lemma csr word:CSRPortInverse.CSRPortInverse.decoded word ->full word.
Proof.
 move=> [k [Mem Match]].
 exact (matched word mask64 (from_nat 64 k) Logic.eq_refl (tag_low k Mem) Match).
Qed.
Definition fence:=from_nat 3 4.
Definition wide r:=bounded r && (low 2 (padded 64 (mask r))==ones 2) &&
 (low 2 (padded 64 (tag r))==ones 2).
Fixpoint checked b xs:=
 if xs is r::t then
  (NutFixed.CSRPortPriority.CSRPortPriority.width b (r::t)==3) && (NutFixed.CSRPortPriority.CSRPortPriority.width b t==3) &&
  ((low 3 (padded 3 (payload r))==fence) ==> wide r) && checked b t
 else true.
Lemma table:checked (bottom true FU) (program true FU).
Proof. vm_compute;reflexivity. Qed.
Lemma mask_cell:check_node dictionary lo_module_0_stmt_10576.
Proof. vm_compute;reflexivity. Qed.
Lemma tag_cell:check_node dictionary lo_module_0_stmt_10577.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Local Notation packet:=(src true).
Local Notation last_fu:=(bottom true FU).
Lemma foot: ~~is_zero (Store.acc (condition last_fu) s) ->full (Store.acc packet s).
Proof.
 pose m:=ones 32. pose t:=from_nat 13 4111.
 have W:=wire snap _ _ (wires true).
 have [Ty Eq]:=band_literal_node choices phase [::] te s 86623%num packet 64 32 m (Logic.eq_refl true: size m <=64)
  Logic.eq_refl W (S.nodes snap _ _ (find_member _ mask_cell)).
 rewrite fit_uint_low in Eq.
 have Len:size (Store.acc 86623%num s)=64 by rewrite Eq size_low.
 have E:=equal_literal_node choices phase [::] te s 86376%num 86623%num 64 13 t (Logic.eq_refl true: size t <=64)
  Logic.eq_refl Len Ty (S.nodes snap _ _ (find_member _ tag_cell)).
 change (~~is_zero (Store.acc 86376%num s) ->full (Store.acc packet s)).
 rewrite E Eq. case H:(_ == _);last discriminate.
 move=> _. exact (matched _ (zext (64-32) m) (zext (64-13) t) Logic.eq_refl Logic.eq_refl (eqP H)).
Qed.
Lemma walk xs:
 CSRPortPriority.CSRPortPriority.equations choices phase s te packet last_fu xs ->
 checked last_fu xs ->
 low 3 (Store.acc (root last_fu xs) s)=fence ->full (Store.acc packet s).
Proof.
 elim:xs=>[|r tail IH] Eq.
 - move=> _. cbn [root].
   rewrite (CSRPortAtomInverse.CSRPortAtomInverse.bottom choices phase s te packet last_fu Eq).
   case Win:(~~is_zero (Store.acc (condition last_fu) s));last discriminate.
   move=> _. exact (foot Win).
 move/andP=>[/andP[/andP[/eqP W /eqP Len] /implyP Cap] OK].
 have A:=CSRPortPriority.CSRPortPriority.select choices phase s te packet last_fu r tail Eq.
 rewrite W Len subnn zext0 in A. cbn [root]. rewrite A (low_low _ (leqnn 3)).
 case Hit:(~~is_zero (Store.acc (test r) s));last
   exact (IH (CSRPortPriority.CSRPortPriority.rest choices phase s te packet last_fu _ _ Eq) OK).
 move=> Selected. have /andP[/andP[B /eqP M] /eqP T]:=Cap (introT eqP Selected).
 have D:=tested choices phase s te packet last_fu (wire snap _ _ (wires true)) r tail Eq B.
 exact (matched _ _ _ M T (eqP (Logic.eq_trans (Logic.eq_sym D) Hit))).
Qed.
Lemma tracked:
 low 3 (Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.ubase true) s)=fence ->
 full (Store.acc packet s).
Proof.
 refine (walk (program true FU) _ table).
 move=> d e M. exact (S.nodes snap _ _ (member true FU _ M)).
Qed.
End Edge.
End PCFenceWide.

Module PCFixedWide.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderOverride.CSRPortDecoderOverride.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma fence_entry {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 C.fit (Fuint 3) (decoded FunctionalUnit true s)=from_nat 3 4 ->
 PCFenceWide.full (Store.acc (word true) s).
Proof.
 move=> s Unit. apply (PCFenceWide.tracked snap).
 have TU:TE.vtyp (ubase true) te=Fuint 3 by apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member true
 (@Snode VarOrder.T (unit true) (@Emux VarOrder.T (ref (uctl true))
 (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase true)))) ltac:(right;by left))) Logic.eq_refl.
 unfold ref in E. rewrite value_mux !value_ref value_literal in E.
 cbn [L.type_of_fexpr] in E. rewrite TU in E.
 change (Store.acc (unit true) s=C.fit (Fuint 3)
   (if ~~is_zero (Store.acc (uctl true) s) then [::true;true;false] else zext 0 (Store.acc (ubase true) s))) in E.
 rewrite (unit_value snap) in Unit.
 change (C.fit (Fuint 3) (C.fit (Fuint 3) (Store.acc (unit true) s))=from_nat 3 4) in Unit.
 rewrite E !fitted_twice in Unit.
 case:(is_zero (Store.acc (uctl true) s)) in Unit;last discriminate.
 change (C.fit (Fuint 3) (zext 0 (Store.acc (ubase true) s))=from_nat 3 4) in Unit.
 by rewrite zext0 fit_uint_low in Unit.
Qed.
Section Issued.
Context {choices phase states sample final} (v:edge_view choices phase states sample final).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
Lemma satp:
 is_zero (Store.acc 78351%num x)=false ->
 Store.acc 8367%num x=from_nat 3 3 /\ Store.acc 8366%num x<>zeros 7.
Proof.
 rewrite (CSRPortIFUFlags.CSRPortIFUFlags.g78351 v) /CSRPortIFUFlags.CSRPortIFUFlags.hit.
 case:(lsb (Store.acc 78938%num x));last discriminate.
 case A:(lsb (Store.acc 78529%num x));last discriminate. move=> _.
 have Wen:=CSRPortIFUFlags.CSRPortIFUFlags.used _ A.
 have H:=f_equal (fun q:bits*bits*bits=>q.1.1) (CSRPortGateWords.CSRPortGateWords.actual snap).
 change (is_zero (Store.acc 78529%num (C.current_values (view_state v)))=false) in Wen.
 change (Store.acc 78529%num x=(CSRPortGateWords.CSRPortGateWords.controls x (Store.acc 78921%num x)).1.1) in H.
 change (is_zero (Store.acc 78529%num x)=false) in Wen.
 rewrite H in Wen.
 case E:(is_zero (CSRPortCandidate.CSRPortCandidate.candidate x)).
 - have K:is_zero ((CSRPortGateWords.CSRPortGateWords.controls x (Store.acc 78921%num x)).1.1)=true.
   { apply CSRPortActivity.CSRPortActivity.disabled.
     apply CSRPortActivity.CSRPortActivity.disabled. exact E. }
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym K) Wen))).
 have [U [_ [_ NZ]]]:=CSRPortCandidate.CSRPortCandidate.decode snap E. exact (conj U NZ).
Qed.
Lemma fence:Store.acc 8409%num x=[::true] ->Store.acc 8351%num x=[::false] ->
 lsb (Store.acc 76463%num x)=true -> Store.acc 8367%num x=from_nat 3 4.
Proof.
 move=> V K.
 have [a [b [c U]]]:=CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.fit_three (Store.acc 7596%num x).
 have Unit:Store.acc 8367%num x=[::a;b;c].
 { unfold lane_store in U |- *. by rewrite (path_value snap _ _ _ _ RFJointNoAGates.p8367) U. }
 have [Tag _]:=CSRPortIFUResolvedFU.CSRPortIFUResolvedFU.dispatch v a b c true false Unit V K.
 by rewrite Tag Unit;destruct a,b,c.
Qed.
Theorem wide init start prefix past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start prefix states past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] states sample false=Some final ->
 is_zero (Store.acc 7680%num x)=false ->
 Store.acc 8409%num x=[::true] ->Store.acc 8351%num x=[::false] ->
 CSRPortPCStride.CSRPortPCStride.four x=true ->
 CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small x=false.
Proof.
 move=> Init Log EX Ready V K Four.
 have Old:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Log.
 subst pkt.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Index _ _ Log.
 have IE:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Log.
 have B:Store.acc 8366%num x=C.fit (Fuint 7) (Store.acc (output Op) issue):=
   IE CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 have Unit:Store.acc 8367%num x=C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue):=
   IE CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 have W:PCFenceWide.full (Store.acc (word true) (C.current_values st)).
 { change ((lsb (Store.acc 76463%num x) || ~~is_zero (Store.acc 78351%num x))=true) in Four.
   case E:(lsb (Store.acc 76463%num x)) in Four.
   - have Gate:=fence V K E. rewrite Unit (Fields FunctionalUnit) in Gate.
     exact (fence_entry Snap Gate).
   change (~~is_zero (Store.acc 78351%num x)=true) in Four.
   have [Gate NZ]:=satp (negbTE Four).
   rewrite B (Fields Op) in NZ. rewrite Unit (Fields FunctionalUnit) in Gate.
   exact (PCFenceWide.csr _ (CSRPortInverseOverride.CSRPortInverseOverride.classified Snap true Gate NZ)). }
 have Inst:=Fields Instruction. rewrite (word_value Snap true) in Inst.
 change (Store.acc 8978%num issue=C.fit (Fuint 64)
    (Store.acc (word true) (C.current_values st))) in Inst.
 have Link:Store.acc 8408%num x=C.fit (Fuint 64) (Store.acc 8978%num issue):=
   IE CSRPortIssueRegisters.CSRPortIssueRegisters.Inst.
 unfold PCFenceWide.full in W.
 rewrite /CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small Link Inst !fit_idempotent
    -(@low_as_extract 2 _ (Logic.eq_refl true)) fit_uint_low (low_low _ (Logic.eq_refl true:2<=64)) W.
 reflexivity.
Qed.
End Issued.
End PCFixedWide.

From NutFixed Require Import CSRPortPCIBFResult CSRPortPCIBFMode CSRPortPCIBFPulse
 CSRPortPCIntake CSRPortIFUIndexSource CSRPortPCIBFForecast CSRPortIFUIndexReplay.
Module PCMarkerSource.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortIFUIndexSource.CSRPortIFUIndexSource
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFForecast.CSRPortPCIBFForecast
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFResult.CSRPortPCIBFResult.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition risk m src:=
 (match m with
  | Idle | Extra=>is_zero (Store.acc 86878%num src)=false
  | Wait=>short src=true
  | Jump=>True end) /\ expect src=true.
Definition affected past:=
 exists issue f pkt n src m,
 RFJointPCOrigin.packet past issue f pkt n src /\
 Store.acc 86762%num src=code m /\ risk m src.
Lemma truncate a n:put (inc a n)=put (inc (put a) n).
Proof.
 unfold put,inc. rewrite !fit_uint_low.
 apply CSRPortPCSumWidth.CSRPortPCSumWidth.plus;last reflexivity.
 by rewrite (low_low _ (leqnn 39)).
Qed.
Lemma regular m x:
 Store.acc 86767%num x=put (record_pc m x) ->
 Store.acc 86766%num x=put (successor m x) ->
 Store.acc 86792%num x=[::short x] ->
 expect x=true -> risk m x.
Proof.
 move=> PC Pred Length Bad. split;last exact Bad.
 rewrite /expect /hit PC Pred in Bad.
 destruct m.
 - cbn [successor record_pc] in Bad.
   rewrite /normal /opt Length in Bad.
   case E:(is_zero (Store.acc 86878%num x)) in Bad |- *.
   + exfalso. case:(short x) in Bad.
     * change (~~(put (inc (Store.acc 81781%num x) 2)==put (inc (put (Store.acc 81781%num x)) 2))=true) in Bad.
       by rewrite (truncate (Store.acc 81781%num x) 2) eqxx in Bad.
     change (~~(put (inc (Store.acc 81781%num x) 4)==put (inc (put (Store.acc 81781%num x)) 4))=true) in Bad.
     by rewrite (truncate (Store.acc 81781%num x) 4) eqxx in Bad.
   reflexivity.
 - cbn [successor record_pc] in Bad.
   rewrite /opt Length in Bad.
   case E:(is_zero (Store.acc 86878%num x)) in Bad |- *.
   + exfalso. move:Bad. by case:(short x);rewrite eqxx.
   reflexivity.
 - cbn [successor record_pc] in Bad.
   case:(short x) in Bad |- *;first reflexivity.
   by rewrite (truncate (Store.acc 86756%num x) 4) eqxx in Bad.
 exact Logic.I.
Qed.
Lemma witness choices init start pre n src:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 NutFixed.RFPortJointPCFetch.RFJointPCFetch.walk pre=Some (n,src) ->expect src=true ->
 forall xs states,logged choices start xs states pre ->
 exists m,Store.acc 86762%num src=code m /\ risk m src.
Proof.
 move=> Init. induction pre as [|a xs IH];first discriminate.
 cbn [NutFixed.RFPortJointPCFetch.RFJointPCFetch.walk]. rewrite /DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance.
 case E:(is_zero (Store.acc 1343%num a) && is_zero (Store.acc 82722%num a));last discriminate.
 case Fire:(is_zero (Store.acc 82683%num a)).
 - case:(is_zero (Store.acc 82725%num a));last discriminate.
   move=> At Bad path states Log. have [p [st [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   exact (IH At Bad _ _ Tail).
 move=> At Bad path states Log. have [p [st [i [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 injection At as N Same. subst src. subst a.
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Tail.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Z:=proj2 (andP E). unfold lane_store in Z.
 rewrite (CSRPortPCIntake.CSRPortPCIntake.cleared Snap) in Z.
 have Clean:CSRPortPCFIFO.CSRPortPCFIFO.clear (C.current_values (view_state v))=false
   by move:Z;case:(CSRPortPCFIFO.CSRPortPCFIFO.clear _).
 have [PC Pred]:=CSRPortPCIBFResult.CSRPortPCIBFResult.pair Snap m Mode Clean.
 have [[_ Length] _]:=CSRPortIFUIndexSource.CSRPortIFUIndexSource.fields Snap Clean.
 exists m. split;first exact Mode. exact (regular m _ PC Pred Length Bad).
Qed.
Lemma strip choices start (post pre:seq Store.t):
 forall path state,logged choices start path state (post++pre) ->
 exists p s,logged choices start p s pre.
Proof.
 induction post as [|a post IH];move=> path state Trace.
 - by exists path,state.
 have [q [st [j [w [Older _]]]]]:=RFProduct.peel _ _ _ _ _ _ Trace.
 exact (IH _ _ Older).
Qed.
Lemma prediction choices start prefix prev x past issue f pkt n src:
 logged choices start prefix prev (x::past) ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 lsb (Store.acc 76079%num x)=expect src.
Proof.
 move=> Log Packet.
 have [Sel [Push [Pos [pre [post [Eq At]]]]]]:=Packet.
 have [p [s [i [v [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have [B _]:=CSRPortPCBrIdxHistory.CSRPortPCBrIdxHistory.history _ _ _ _ Sel _ _ _ _ _ v Tail.
 have Q:=PCBrIdxFields.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Tail.
 change (Store.acc 8944%num issue=C.fit (Fuint 4) (Store.acc 3354%num pkt)) in Q.
 subst past.
 have [I _]:=CSRPortPCBrIdxHistory.CSRPortPCBrIdxHistory.intake _ _ _ post pkt _ _ At _ _ Tail.
 have [A _]:=CSRPortPCBrIdxLink.CSRPortPCBrIdxLink.seen _ _ _ post pkt _ _ At _ _ Tail.
 rewrite Q I A !fit_idempotent in B. rewrite B.
 reflexivity.
Qed.
Theorem quiet choices init start prefix prev x past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start prefix prev (x::past) ->
 is_zero (Store.acc 7680%num x)=false ->
 ~affected past ->lsb (Store.acc 76079%num x)=false.
Proof.
 move=> Init Log NZ Safe.
 have [issue [f [pkt [n [src [Packet _]]]]]]:=
   CSRPortPCReadyOrigin.CSRPortPCReadyOrigin.actual _ _ _ _ _ _ _ Init Log NZ.
 rewrite (prediction _ _ _ _ _ _ _ _ _ _ _ Log Packet).
 case Flag:(expect src);last reflexivity.
 have [_ [_ [_ [pre [post [Eq At]]]]]]:=Packet.
 have [p [s [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst past.
 exfalso. apply Safe.
 have [path [state Earlier]]:=strip choices start post (pkt::pre) _ _ Tail.
 have [q [st [j [w [Older _]]]]]:=RFProduct.peel _ _ _ _ _ _ Earlier.
 have [m [Mode Risk]]:=witness _ _ _ _ _ _ Init At Flag _ _ Older.
 exists issue,f,pkt,n,src,m. exact (conj Packet (conj Mode Risk)).
Qed.
Theorem exact_marker choices init start prefix prev x past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start prefix prev (x::past) ->
 is_zero (Store.acc 7680%num x)=false ->
 (lsb (Store.acc 76079%num x)=false <-> ~affected past).
Proof.
 move=> Init Log Live. split;last exact (quiet _ _ _ _ _ _ _ Init Log Live).
 move=> Clear [issue [f [pkt [n [src [m [Packet [_ [_ Flag]]]]]]]]].
 by rewrite (prediction _ _ _ _ _ _ _ _ _ _ _ Log Packet) Flag in Clear.
Qed.
(* Conditional necessity is local to the sequential ALU path.  It says
   nothing about whether that path or a later observation is reachable. *)
Theorem sequential_step choices init start xs final u w x past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::x::past) ->
 CSRPortPCResolved.CSRPortPCResolved.ordered (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->PCForwardRange.path x u ->
 (CSRPortPCObserved.CSRPortPCObserved.step x u <->
  CSRPortPCSumWidth.CSRPortPCSumWidth.canonical (CSRPortPCSequential.CSRPortPCSequential.advance u) /\
  ~affected past).
Proof.
 move=> Init Log Prior Live Fire Path.
 refine (iff_trans (PCForwardRange.actual _ _ _ _ _ _ _ _ _ Init Log Prior Live Fire Path) _).
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [earlier [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 have NZ:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [Left Right]:= exact_marker _ _ _ _ _ _ _ Init Old NZ.
 split;move=> [Accept Rest].
 - exact (conj Accept (Left Rest)).
 exact (conj Accept (Right Rest)).
Qed.
End PCMarkerSource.

Module PCOriginMask.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Definition jr0:=from_nat 12 2 ++ from_nat 4 8.
Definition safe x z past:=
 if low 16 (Store.acc 19145%num z)==jr0 then PCFallThrough.direction x
 else ~PCMarkerSource.affected past.
Lemma fill word:extract 11 7 word=zeros 5 ->
 low 16 (andB word (PCOpInverse.compact true).1)=low 16 word.
Proof.
 move=> Zero.
 have S:12+4=size (low 16 word) by rewrite size_low.
 have D:=cat_low_high S. rewrite (low_low _ (Logic.eq_refl true:12<=16)) in D.
 have T:7+5=size (low 12 word) by rewrite size_low.
 have E:=cat_low_high T. rewrite (low_low _ (Logic.eq_refl true:7<=12)) in E.
 change (high 5 (low 12 word)=zeros 5) in Zero. rewrite Zero in E.
 have A:=andB1 (low 7 word). rewrite size_low in A.
 have B:=andB1 (high 4 (low 16 word)). rewrite size_high in B.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 change (andB (low 16 word) ((ones 7 ++ zeros 5) ++ ones 4)=low 16 word).
 rewrite -D -E.
 Set Silent.
 have W:size (low 7 word ++ zeros 5)= 12 by rewrite size_cat size_low size_zeros.
 rewrite (NutFixed.RFPortJointWBMatch.RFJointWBMatch.andB_cat 12 (low 7 word ++ zeros 5) _ (ones 7 ++ zeros 5) _ W Logic.eq_refl).
 by rewrite (NutFixed.RFPortJointWBMatch.RFJointWBMatch.andB_cat 7 (low 7 word) _ (ones 7) _ (size_low _ _) Logic.eq_refl) A B.
Qed.
Lemma compact {choices phase states sample final} (u:edge_view choices phase states sample final):
 let z:=lane_store u in
 CSRPortData.CSRPortData.active z 11610%num=true ->
 CSRPortData.CSRPortData.active z 19315%num=false ->
 (low 16 (Store.acc 19145%num z)==jr0)=false ->
 PCNonTransfer.compact_ok z.
Proof.
 move=> z Live Clear Other b Match Zero.
 have Eq:=f_equal (low 16) Match.
 rewrite (low_low _ (Logic.eq_refl true:16<=32)) in Eq.
 have Sum:=fill _ Zero.
 destruct b.
 - rewrite Sum in Eq.
   have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
   have [Away _]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet SU Clear.
   have Bad:=CSRPortCompactBreak.CSRPortCompactBreak.active_break SU Live (Logic.eq_sym Eq).
   by rewrite Away in Bad.
 change (jr0=low 16 (andB (Store.acc 19145%num z) (PCOpInverse.compact true).1)) in Eq.
 by rewrite Sum in Eq;rewrite -Eq eqxx in Other.
Qed.
End PCOriginMask.

From NutFixed Require Import CSRPortXRetDUT.
Module PCWindowInstruction.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortTransaction.CSRPortTransaction CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket
 CSRPortEventTrace.CSRPortEventTrace.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem instruction {choices p0 p1 p2 prev i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 prev i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) init start path past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start path s0 (lane_store v::past) ->
 CSRPortEventRequests.CSRPortEventRequests.checked (lane_store v) (lane_store u) (origin past) ->
 active (lane_store u) 11610%num=true ->active (lane_store u) 19315%num=false ->
 CSRPortCommandAlignment.CSRPortCommandAlignment.instruction (lane_store v) (lane_store u).
Proof.
 move=> Init A [Flags Async].
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 move=> Live Low.
 have [NoBreak [NoPage NoIllegal]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet SU Low.
 have [_ [Access [Ill [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags Live.
 have Err:=Ill (conj NoBreak NoPage).
 rewrite NoIllegal in Err.
 have Legal:=proj2 (proj1 (Bool.orb_false_iff _ _) Err).
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Valid:active (lane_store v) 75994%num=true by rewrite /active On.
 have [Quiet _]:=Async Valid.
 have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
 { move:Quiet Access Page. case:(origin past)=>[[pkt p]|];last by [].
   move=> Quiet Access Page. split;first by rewrite Quiet.
   exact (conj Access (Logic.eq_trans Page NoPage)). }
 have [M S0]:=CSRPortCommandCommit.CSRPortCommandCommit.tags SU Live NoIllegal.
 have Eq:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u Live NoPage.
 have Same:low 32 (Store.acc 19145%num (lane_store u))=
   CSRPortOpcode.CSRPortOpcode.instruction (Store.acc 76035%num (lane_store v)).
 { rewrite Eq /CSRPortOpcode.CSRPortOpcode.instruction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact (low_low _ (leqnn 32)). }
 rewrite Same in M. rewrite Same in S0.
 apply (CSRPortCommandAlignment.CSRPortCommandAlignment.align _ _ _ M S0).
 - move=> c Full Code.
   have [Enable Flush]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u Live.
   have Actual:=CSRPortCommandEX.CSRPortCommandEX.function_code _ _ _ _ _ _ _ c Init A Full Code Clear Enable Flush.
   have [Ready _]:=CSRPortXRetDUT.CSRPortXRetDUT.run (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ Actual.
   exact (conj Ready (proj2 (proj2 Actual))).
 move=> Ready.
 have [One|Compact]:=CSRPortCommandFilter.CSRPortCommandFilter.candidates _ _ _ _ _ _ _ Init A Ready Clear Legal.
 - exact One.
 have Ref:low 16 (Store.acc 19145%num (lane_store u))=CSRPortCompactBreak.CSRPortCompactBreak.code.
 { rewrite Eq. exact Compact. }
 have Raised:=CSRPortCompactBreak.CSRPortCompactBreak.active_break SU Live Ref.
 by rewrite NoBreak in Raised.
Qed.
End PCWindowInstruction.

Module PCFromEvents.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCFuture.CSRPortPCFuture CSRPortPCObserved.CSRPortPCObserved
 CSRPortPCSumWidth.CSRPortPCSumWidth CSRPortIFUActualChoice.CSRPortIFUActualChoice
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCSources
 CSRPortEventRequests.CSRPortEventRequests CSRPortEventTrace.CSRPortEventTrace
 CSRPortEventPacked.CSRPortEventPacked EventPortSources.EventPortSources EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition normal x z past:=
 (CSRPortPCStride.CSRPortPCStride.four x=false ->
 PCFallThrough.branch z=false -> PCNoReturn.reserved x /\ PCOriginMask.safe x z past) /\
 canonical (CSRPortPCSequential.CSRPortPCSequential.advance z).
Definition return_case x p1 s0 s1 super:=
 CSRPortStored.CSRPortStored.prior (CSRPortPCEpcAnchor.CSRPortPCEpcAnchor.source super) p1 (Some s0) s1 /\
 canonical (nbits.NBitsDef.low 64 (CSRPortPCEpcTarget.CSRPortPCEpcTarget.epc x super)).
Definition remaining x z past p1 s0 s1:=
 if is_zero (Store.acc 19315%num z) then
  match CSRPortPCDestination.CSRPortPCDestination.route z with
  | Here=>normal x z past
  | Offset | Call | Jump | Indirect=>canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected z)
  | Supervisor=>return_case x p1 s0 s1 true
  | Machine=>return_case x p1 s0 s1 false
  end
 else if CSRPortPCStride.CSRPortPCStride.four x then
  PCCollision.fits (PCCollision.increment x) (CSRPortPCTrapReference.CSRPortPCTrapReference.reference z)
 else Store.acc 76658%num x=Store.acc 19164%num z /\
  (Store.acc 76658%num x=[::true;true] \/
   CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RMedeleg p1 (Some s0) s1) /\
  saved x p1 s0 s1 /\ CSRPortPCTrapMatch.CSRPortPCTrapMatch.limits z.
Lemma recover x z past p1 s0 s1:
 silent (origin past) -> raised (PCTrapDelivery.outgoing x past)=raised (physical z) ->
 cause (PCTrapDelivery.outgoing x past)=cause (physical z) ->
 ~~is_zero (Store.acc 19315%num z)=raised (physical z) ->
 (is_zero (Store.acc 19315%num z)=true ->is_zero (Store.acc 75730%num z)=false) ->
 (is_zero (Store.acc 19315%num z)=true ->forall super,
  PCCommandClass.code (CSRPortPCDestination.CSRPortPCDestination.route z)=Some super ->PCXRetControl.packet x super) ->
 (is_zero (Store.acc 19315%num z)=true ->CSRPortPCDestination.CSRPortPCDestination.route z=Here ->
  PCNoReturn.reserved x -> is_zero (Store.acc 78459%num x)=true) ->
 (is_zero (Store.acc 19315%num z)=true -> is_zero (Store.acc 75730%num z)=false ->
  calm x past ->CSRPortPCDestination.CSRPortPCDestination.route z=Here -> PCFallThrough.branch z=true ->
  is_zero (Store.acc 78459%num x)=true /\ PCFallThrough.direction x) ->
 (is_zero (Store.acc 19315%num z)=true -> is_zero (Store.acc 75730%num z)=false ->
   CSRPortPCDestination.CSRPortPCDestination.route z=Here -> PCFallThrough.branch z=false -> PCOriginMask.safe x z past -> PCFallThrough.direction x) ->
 (CSRPortPCStride.CSRPortPCStride.four x=true -> CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small x=false) ->
 remaining x z past p1 s0 s1 -> boundary x z past p1 s0 s1 \/
 PCCollision.request x z /\ CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small x=false.
Proof.
 move=> Quiet Same Cause Decision Fetch Packet OffCase Fall Marker Wide. rewrite /remaining /boundary.
 case Time:(is_zero (Store.acc 19315%num z)) in Decision |- *.
 - move=> Condition. left. move:Condition. have Calm:calm x past.
   { split;first by move=> _. by rewrite Same -Decision. }
   have Command:=Packet Time.
   case Route:(CSRPortPCDestination.CSRPortPCDestination.route z) in Command |- *.
   2:exact (fun H=>conj Calm H).
   2:exact (fun H=>conj Calm H).
   2:exact (fun H=>conj Calm H).
   2:exact (fun H=>conj Calm H).
   2:exact (fun H=>conj Calm (conj (Command true Logic.eq_refl) H)).
   2:exact (fun H=>conj Calm (conj (Command false Logic.eq_refl) H)).
   move=> [Gate Cover]. split;last first.
   { split;first exact Cover.
     case Four:(CSRPortPCStride.CSRPortPCStride.four x).
     - move=> _. exact (Wide Four).
     by rewrite (Fetch Time);discriminate. }
   move=> Off. case Branch:(PCFallThrough.branch z).
   + have [Enabled Hit]:=Fall Time (Fetch Time) Calm Route Branch.
     exact (conj Enabled (conj Calm Hit)).
   have [Enabled Hit]:=Gate Off Branch.
   exact (conj (OffCase Time Route Enabled) (conj Calm (Marker Time (Fetch Time) Route Branch Hit))).
 case Off:(CSRPortPCStride.CSRPortPCStride.four x).
 - move=> Bound. right. exact (conj (conj Off (conj Time Bound)) (Wide Off)).
 move=> [Mode [Grant Limits]]. left. split;first reflexivity. split.
 - split;first by move=> _. by rewrite Same -Decision.
 split;last exact Limits. split;first exact Mode.
 case: Grant=>[MachineMode|Delegation];first by left.
 right. split;last exact Delegation. exact Cause.
Qed.
Definition local_cases (old:RFJoint.rule) choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 PCReservedChoice.ticket (lane_store v) (lane_store u) /\
 PCReservedChoice.suitable choices (F.Cycle (size prefix)) (lane_store u) \/
 remaining (lane_store v) (lane_store u) past (F.Cycle (size (rcons prefix i0))) s0 s1.

Definition observed (old:RFJoint.rule) choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 CSRPortEventRequests.CSRPortEventRequests.checked (lane_store v) (lane_store u)
   (CSRPortEventTrace.CSRPortEventTrace.origin past).
Definition aligned choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 CSRPortData.CSRPortData.active (lane_store u) 11610%num=true ->
 lsb (Store.acc 19147%num (lane_store u))=false.

Lemma all_events old choices inputs:
 CSRPortModeTime.CSRPortModeTime.windows choices inputs
  (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 observed old choices inputs.
Proof.
 move=> Events start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Order Fire Later.
 unfold recorded in Split,Log.
 have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Pre.
 have Parts:samples inputs=cat prefix (i0::i1::i2::rest) by rewrite Split !cat_rcons.
 have Window:=Events start prefix i0 i1 i2 rest prev s0 s1 final v.
 rewrite -(size_rcons prefix i0) -(size_rcons (rcons prefix i0) i1) in Window.
 exact (Window w u Init Parts Trace EX Mid WB (lane_store w) past Log).
Qed.
Lemma even choices inputs result:
 generated_lo_run choices inputs=Some result -> aligned choices inputs.
Proof.
 move=> Run start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Prior On.
 unfold recorded in Split,Log.
 have Live:=negbTE On.
 have Fire:fires (lane_store w)=true by rewrite -(proj1 (pulse w u)).
 have Old:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
 have Cut:samples inputs=cat (rcons prefix i0) (i1::i2::rest) by rewrite Split !cat_rcons.
 have Ready:=CSRPortPCObserved.CSRPortPCObserved.entry v w u Fire.
 have Even:=CSRPortIFUReadyEven.CSRPortIFUReadyEven.history _ _ _ _ _ _ _ Run Init Old _ Cut Ready.
 have Eq:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Prior).
 by rewrite Eq /CSRPortPCResolved.CSRPortPCResolved.head (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back v w u Live).
Qed.
Theorem checked old (Valid:RFJoint.proved old) choices inputs result:
 generated_lo_run choices inputs=Some result ->
 observed old choices inputs ->
 local_cases old choices inputs -> CSRPortPCSources.checked old choices inputs.
Proof.
 move=> Run Events Local0 start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Prior Fire Later.
 unfold recorded in Split,Log.
 have Boundary:=Local0 start prefix final rest past prev i0 s0 i1 s1 i2 v w u Init Split Pre EX Mid WB Log Earlier Prior Fire Later.
 have Live:=CSRPortPCRegular.CSRPortPCRegular.active _ _ _ _ _ _ _ Log Fire.
 have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Pre.
 have Parts:samples inputs=cat prefix (i0::i1::i2::rest) by rewrite Split !cat_rcons.
 have [Flags Async]:=Events start prefix final rest past prev i0 s0 i1 s1 i2 v w u Init Split Pre EX Mid WB Log Earlier Prior Fire Later.
 have [_ Capt]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have On:CSRPortData.CSRPortData.active (lane_store v) 75994%num=true
    by rewrite /CSRPortData.CSRPortData.active Capt.
 have [Quiet _]:=Async On.
 have Ref:=EventPortSources.EventPortSources.reference_decision (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u).
 have [Data Cause]:=CSRPortEventRequests.CSRPortEventRequests.priority _ _ _
   (conj Flags Async) (negbT Live).
 rewrite -(CSRPortEventRequests.CSRPortEventRequests.expanded v EX) in Data Cause.
 change (raised (PCTrapDelivery.outgoing (lane_store v) past)=raised (physical (lane_store u))) in Data.
 change (cause (PCTrapDelivery.outgoing (lane_store v) past)=cause (physical (lane_store u))) in Cause.
 destruct Boundary as [[Ticket Suitable]|Boundary].
 - left. split;last exact Suitable. split;first exact Ticket.
   have No:=proj1 (proj2 Ticket).
   have Calm:CSRPortPCSources.calm (lane_store v) past.
   { split;first by move=> _. by rewrite Data -Ref No. }
   exact (CSRPortPCSources.no_trap v Init Pre Calm).
 right.
   have Actual:=CSRPortAlignHistory.CSRPortAlignHistory.actual choices inputs result Run
     start prefix i0 i1 i2 rest prev s0 s1 final v.
   rewrite -(size_rcons prefix i0) -(size_rcons (rcons prefix i0) i1) in Actual.
   have Old:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
   have Ready:=CSRPortPCObserved.CSRPortPCObserved.entry v w u Fire.
   have PC:=even choices inputs result Run start prefix final rest past prev i0 s0 i1 s1 i2 v w u
      Init Split Pre EX Mid WB Log Prior (negbT Live).
   have Aligned:=Actual w u Init Parts Trace EX Mid WB (PCFallThrough.matched u (negbT Live) PC).
 have [ValidEX Kill]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u (negbT Live).
 have Wide:=PCFixedWide.wide v _ _ _ _ Init Pre EX (proj1 Ready) ValidEX Kill.
 refine (recover _ _ _ _ _ _ Quiet Data Cause Ref _ _ _ _ _ Wide Boundary).
 - move=> Low.
   have No:CSRPortData.CSRPortData.active (lane_store u) 19315%num=false
     by rewrite /CSRPortData.CSRPortData.active Low.
   have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
   have [_ [Good _]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet SU No.
   have Go:=CSRPortFetchPage.CSRPortFetchPage.actual SU.
   change (CSRPortData.CSRPortData.active (lane_store u) 65828%num=
      (CSRPortData.CSRPortData.active (lane_store u) 11610%num &&
       ~~CSRPortData.CSRPortData.active (lane_store u) 75730%num)) in Go.
   change (CSRPortData.CSRPortData.active (lane_store u) 65828%num=false) in Good.
   rewrite Good /CSRPortData.CSRPortData.active Live negbK in Go.
   exact (Logic.eq_sym Go).
 - move=> Low. refine (PCCommandClass.packet u (lane_store v) _).
     apply (PCWindowInstruction.instruction v w u _ _ _ _ Init Old (conj Flags Async) (negbT Live)).
     by rewrite /CSRPortData.CSRPortData.active Low.
 - move=> Low Here Safe.
 have NoneRaised:CSRPortData.CSRPortData.active (lane_store u) 19315%num=false
   by rewrite /CSRPortData.CSRPortData.active Low.
 have Off:raised (signals (lane_store v) (origin past))=false.
 { rewrite -(CSRPortEventRequests.CSRPortEventRequests.expanded v EX).
   change (raised (PCTrapDelivery.outgoing (lane_store v) past)=false).
   by rewrite Data -Ref Low. }
 unfold ProtocolRun.initial_run in Init.
 exact (PCNoReturn.off v w u _ _ _ _ Init Pre EX (conj Flags Async) (negbT Live) NoneRaised Here Off Safe).
 - move=> Low Fetch Calm Here Branch.
   unfold ProtocolRun.initial_run in Init.
   have Clear:=CSRPortPCSources.no_trap v Init Pre Calm.
   exact (PCFallThrough.fall old Valid v w u _ _ _ _ Init Log Earlier Fire Live Fetch Clear Aligned Here Branch).
 - move=> Low Fetch Here Branch.
   rewrite /PCOriginMask.safe.
   case Raw:(nbits.NBitsDef.low 16 (Store.acc 19145%num (lane_store u))==PCOriginMask.jr0);first by [].
   have No:CSRPortData.CSRPortData.active (lane_store u) 19315%num=false
     by rewrite /CSRPortData.CSRPortData.active Low.
   have Short:=PCOriginMask.compact u (negbT Live) No Raw.
   have Absent:=PCNonTransfer.absent_gate _ Aligned Here Branch.
   unfold ProtocolRun.initial_run in Init.
   move=> Safe. apply (proj2 (PCDecodeOrigin.marker v w u _ _ _ _ Init Pre EX Fire Live Fetch Absent Short)).
   exact (PCMarkerSource.quiet _ _ _ _ _ _ _ Init Old (proj1 Ready) Safe).
Qed.
End PCFromEvents.

From NutProof Require Import LoExpressionFacts ImmediatePayloadNodeSemantics DecoderMaskMismatchProjection
 BooleanNodeZero OpcodeWordProjection.
From NutFixed Require Import RFPortJointPC CSRPortFrontendTypes CSRPortFrontendReplay CSRPortFrontendGate.
Module PCNoJR.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortFrontendTypes.CSRPortFrontendTypes BooleanNodeZero.BooleanNodeZero
 DecoderMaskMismatchProjection.DecoderMaskMismatchProjection
 LoRunPrefixSamples.LoRunPrefixSamples RFObservation RFJointPCFetch.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* The original frontend predicate has 106 comparisons.  At 0x8002 only
   C.JR and C.MV pass the masked comparison.  Both require nonzero fields. *)
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Hypothesis Opcode:low 16 (Store.acc 82681%num s)=PCOriginMask.jr0.
Lemma instruction_low:low 16 (Store.acc 82034%num s)=PCOriginMask.jr0.
Proof.
 have Low:=OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase [::] te s
    82034%num 82681%num 64 31 16 Logic.eq_refl (at_width snap 0 Logic.eq_refl) (S.nodes snap _ _ (at_position 0 Logic.eq_refl)).
 exact (Logic.eq_trans Low Opcode).
Qed.
Lemma zero_82327 : Store.acc 82327%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82330%num) (82327%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; true; true; true; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 178 Logic.eq_refl)) (S.nodes snap _ _ (at_position 179 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82326 : Store.acc 82326%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82329%num) (82326%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 180 Logic.eq_refl)) (S.nodes snap _ _ (at_position 181 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82325 : Store.acc 82325%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82325%num) (82327%num) (82326%num) (at_width snap 6 Logic.eq_refl) (at_width snap 7 Logic.eq_refl) zero_82327 zero_82326 (S.nodes snap _ _ (at_position 182 Logic.eq_refl))). Qed.
Lemma zero_82324 : Store.acc 82324%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82328%num) (82324%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 183 Logic.eq_refl)) (S.nodes snap _ _ (at_position 184 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82316 : Store.acc 82316%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82316%num) (82325%num) (82324%num) (at_width snap 8 Logic.eq_refl) (at_width snap 9 Logic.eq_refl) zero_82325 zero_82324 (S.nodes snap _ _ (at_position 185 Logic.eq_refl))). Qed.
Lemma zero_82320 : Store.acc 82320%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82323%num) (82320%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 186 Logic.eq_refl)) (S.nodes snap _ _ (at_position 187 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82319 : Store.acc 82319%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82322%num) (82319%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 188 Logic.eq_refl)) (S.nodes snap _ _ (at_position 189 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82318 : Store.acc 82318%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82318%num) (82320%num) (82319%num) (at_width snap 10 Logic.eq_refl) (at_width snap 11 Logic.eq_refl) zero_82320 zero_82319 (S.nodes snap _ _ (at_position 190 Logic.eq_refl))). Qed.
Lemma zero_82317 : Store.acc 82317%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82321%num) (82317%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 191 Logic.eq_refl)) (S.nodes snap _ _ (at_position 192 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82315 : Store.acc 82315%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82315%num) (82318%num) (82317%num) (at_width snap 12 Logic.eq_refl) (at_width snap 13 Logic.eq_refl) zero_82318 zero_82317 (S.nodes snap _ _ (at_position 193 Logic.eq_refl))). Qed.
Lemma zero_82313 : Store.acc 82313%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82313%num) (82316%num) (82315%num) (at_width snap 14 Logic.eq_refl) (at_width snap 15 Logic.eq_refl) zero_82316 zero_82315 (S.nodes snap _ _ (at_position 194 Logic.eq_refl))). Qed.
Lemma zero_82158 : Store.acc 82158%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82158%num) (82314%num) (82313%num) (at_width snap 16 Logic.eq_refl) (at_width snap 17 Logic.eq_refl) (or_intror zero_82313) (S.nodes snap _ _ (at_position 195 Logic.eq_refl))). Qed.
Lemma zero_82260 : Store.acc 82260%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82312%num) (82260%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 196 Logic.eq_refl)) (S.nodes snap _ _ (at_position 197 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82259 : Store.acc 82259%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82311%num) (82259%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 198 Logic.eq_refl)) (S.nodes snap _ _ (at_position 199 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82258 : Store.acc 82258%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82258%num) (82260%num) (82259%num) (at_width snap 18 Logic.eq_refl) (at_width snap 19 Logic.eq_refl) zero_82260 zero_82259 (S.nodes snap _ _ (at_position 200 Logic.eq_refl))). Qed.
Lemma zero_82257 : Store.acc 82257%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82310%num) (82257%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 201 Logic.eq_refl)) (S.nodes snap _ _ (at_position 202 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82256 : Store.acc 82256%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82256%num) (82258%num) (82257%num) (at_width snap 20 Logic.eq_refl) (at_width snap 21 Logic.eq_refl) zero_82258 zero_82257 (S.nodes snap _ _ (at_position 203 Logic.eq_refl))). Qed.
Lemma zero_82255 : Store.acc 82255%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82309%num) (82255%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 204 Logic.eq_refl)) (S.nodes snap _ _ (at_position 205 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82254 : Store.acc 82254%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82254%num) (82256%num) (82255%num) (at_width snap 22 Logic.eq_refl) (at_width snap 23 Logic.eq_refl) zero_82256 zero_82255 (S.nodes snap _ _ (at_position 206 Logic.eq_refl))). Qed.
Lemma zero_82253 : Store.acc 82253%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82308%num) (82253%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 207 Logic.eq_refl)) (S.nodes snap _ _ (at_position 208 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82252 : Store.acc 82252%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82252%num) (82254%num) (82253%num) (at_width snap 24 Logic.eq_refl) (at_width snap 25 Logic.eq_refl) zero_82254 zero_82253 (S.nodes snap _ _ (at_position 209 Logic.eq_refl))). Qed.
Lemma zero_82251 : Store.acc 82251%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82307%num) (82251%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 210 Logic.eq_refl)) (S.nodes snap _ _ (at_position 211 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82250 : Store.acc 82250%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82250%num) (82252%num) (82251%num) (at_width snap 26 Logic.eq_refl) (at_width snap 27 Logic.eq_refl) zero_82252 zero_82251 (S.nodes snap _ _ (at_position 212 Logic.eq_refl))). Qed.
Lemma zero_82249 : Store.acc 82249%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82306%num) (82249%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 13 [:: true; true; false; false; true; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 213 Logic.eq_refl)) (S.nodes snap _ _ (at_position 214 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82248 : Store.acc 82248%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82248%num) (82250%num) (82249%num) (at_width snap 28 Logic.eq_refl) (at_width snap 29 Logic.eq_refl) zero_82250 zero_82249 (S.nodes snap _ _ (at_position 215 Logic.eq_refl))). Qed.
Lemma zero_82247 : Store.acc 82247%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82305%num) (82247%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 216 Logic.eq_refl)) (S.nodes snap _ _ (at_position 217 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82246 : Store.acc 82246%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82246%num) (82248%num) (82247%num) (at_width snap 30 Logic.eq_refl) (at_width snap 31 Logic.eq_refl) zero_82248 zero_82247 (S.nodes snap _ _ (at_position 218 Logic.eq_refl))). Qed.
Lemma zero_82245 : Store.acc 82245%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82304%num) (82245%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 31 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 219 Logic.eq_refl)) (S.nodes snap _ _ (at_position 220 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82244 : Store.acc 82244%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82244%num) (82246%num) (82245%num) (at_width snap 32 Logic.eq_refl) (at_width snap 33 Logic.eq_refl) zero_82246 zero_82245 (S.nodes snap _ _ (at_position 221 Logic.eq_refl))). Qed.
Lemma zero_82243 : Store.acc 82243%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82303%num) (82243%num) (82034%num) 32 16 7 [:: true; true; true; true; true; true; true] 6 [:: true; true; true; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 222 Logic.eq_refl)) (S.nodes snap _ _ (at_position 223 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82242 : Store.acc 82242%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82242%num) (82244%num) (82243%num) (at_width snap 34 Logic.eq_refl) (at_width snap 35 Logic.eq_refl) zero_82244 zero_82243 (S.nodes snap _ _ (at_position 224 Logic.eq_refl))). Qed.
Lemma zero_82241 : Store.acc 82241%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82302%num) (82241%num) (82034%num) 32 16 7 [:: true; true; true; true; true; true; true] 5 [:: true; true; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 225 Logic.eq_refl)) (S.nodes snap _ _ (at_position 226 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82240 : Store.acc 82240%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82240%num) (82242%num) (82241%num) (at_width snap 36 Logic.eq_refl) (at_width snap 37 Logic.eq_refl) zero_82242 zero_82241 (S.nodes snap _ _ (at_position 227 Logic.eq_refl))). Qed.
Lemma zero_82239 : Store.acc 82239%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82301%num) (82239%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 228 Logic.eq_refl)) (S.nodes snap _ _ (at_position 229 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82238 : Store.acc 82238%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82238%num) (82240%num) (82239%num) (at_width snap 38 Logic.eq_refl) (at_width snap 39 Logic.eq_refl) zero_82240 zero_82239 (S.nodes snap _ _ (at_position 230 Logic.eq_refl))). Qed.
Lemma zero_82237 : Store.acc 82237%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82300%num) (82237%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 231 Logic.eq_refl)) (S.nodes snap _ _ (at_position 232 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82236 : Store.acc 82236%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82236%num) (82238%num) (82237%num) (at_width snap 40 Logic.eq_refl) (at_width snap 41 Logic.eq_refl) zero_82238 zero_82237 (S.nodes snap _ _ (at_position 233 Logic.eq_refl))). Qed.
Lemma zero_82235 : Store.acc 82235%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82299%num) (82235%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 234 Logic.eq_refl)) (S.nodes snap _ _ (at_position 235 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82234 : Store.acc 82234%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82234%num) (82236%num) (82235%num) (at_width snap 42 Logic.eq_refl) (at_width snap 43 Logic.eq_refl) zero_82236 zero_82235 (S.nodes snap _ _ (at_position 236 Logic.eq_refl))). Qed.
Lemma zero_82233 : Store.acc 82233%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82298%num) (82233%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 237 Logic.eq_refl)) (S.nodes snap _ _ (at_position 238 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82232 : Store.acc 82232%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82232%num) (82234%num) (82233%num) (at_width snap 44 Logic.eq_refl) (at_width snap 45 Logic.eq_refl) zero_82234 zero_82233 (S.nodes snap _ _ (at_position 239 Logic.eq_refl))). Qed.
Lemma zero_82231 : Store.acc 82231%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82297%num) (82231%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 240 Logic.eq_refl)) (S.nodes snap _ _ (at_position 241 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82230 : Store.acc 82230%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82230%num) (82232%num) (82231%num) (at_width snap 46 Logic.eq_refl) (at_width snap 47 Logic.eq_refl) zero_82232 zero_82231 (S.nodes snap _ _ (at_position 242 Logic.eq_refl))). Qed.
Lemma zero_82229 : Store.acc 82229%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82296%num) (82229%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 243 Logic.eq_refl)) (S.nodes snap _ _ (at_position 244 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82228 : Store.acc 82228%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82228%num) (82230%num) (82229%num) (at_width snap 48 Logic.eq_refl) (at_width snap 49 Logic.eq_refl) zero_82230 zero_82229 (S.nodes snap _ _ (at_position 245 Logic.eq_refl))). Qed.
Lemma zero_82227 : Store.acc 82227%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82295%num) (82227%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; false; true; true; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 246 Logic.eq_refl)) (S.nodes snap _ _ (at_position 247 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82226 : Store.acc 82226%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82226%num) (82228%num) (82227%num) (at_width snap 50 Logic.eq_refl) (at_width snap 51 Logic.eq_refl) zero_82228 zero_82227 (S.nodes snap _ _ (at_position 248 Logic.eq_refl))). Qed.
Lemma zero_82225 : Store.acc 82225%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82294%num) (82225%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 249 Logic.eq_refl)) (S.nodes snap _ _ (at_position 250 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82224 : Store.acc 82224%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82224%num) (82226%num) (82225%num) (at_width snap 52 Logic.eq_refl) (at_width snap 53 Logic.eq_refl) zero_82226 zero_82225 (S.nodes snap _ _ (at_position 251 Logic.eq_refl))). Qed.
Lemma zero_82223 : Store.acc 82223%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82293%num) (82223%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 252 Logic.eq_refl)) (S.nodes snap _ _ (at_position 253 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82222 : Store.acc 82222%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82222%num) (82224%num) (82223%num) (at_width snap 54 Logic.eq_refl) (at_width snap 55 Logic.eq_refl) zero_82224 zero_82223 (S.nodes snap _ _ (at_position 254 Logic.eq_refl))). Qed.
Lemma zero_82221 : Store.acc 82221%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82292%num) (82221%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 255 Logic.eq_refl)) (S.nodes snap _ _ (at_position 256 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82220 : Store.acc 82220%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82220%num) (82222%num) (82221%num) (at_width snap 56 Logic.eq_refl) (at_width snap 57 Logic.eq_refl) zero_82222 zero_82221 (S.nodes snap _ _ (at_position 257 Logic.eq_refl))). Qed.
Lemma zero_82219 : Store.acc 82219%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82291%num) (82219%num) (82034%num) 32 16 7 [:: true; true; true; true; true; true; true] 7 [:: true; true; true; true; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 258 Logic.eq_refl)) (S.nodes snap _ _ (at_position 259 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82218 : Store.acc 82218%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82218%num) (82220%num) (82219%num) (at_width snap 58 Logic.eq_refl) (at_width snap 59 Logic.eq_refl) zero_82220 zero_82219 (S.nodes snap _ _ (at_position 260 Logic.eq_refl))). Qed.
Lemma zero_82217 : Store.acc 82217%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82290%num) (82217%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; true; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 261 Logic.eq_refl)) (S.nodes snap _ _ (at_position 262 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82216 : Store.acc 82216%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82216%num) (82218%num) (82217%num) (at_width snap 60 Logic.eq_refl) (at_width snap 61 Logic.eq_refl) zero_82218 zero_82217 (S.nodes snap _ _ (at_position 263 Logic.eq_refl))). Qed.
Lemma zero_82215 : Store.acc 82215%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82289%num) (82215%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 264 Logic.eq_refl)) (S.nodes snap _ _ (at_position 265 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82214 : Store.acc 82214%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82214%num) (82216%num) (82215%num) (at_width snap 62 Logic.eq_refl) (at_width snap 63 Logic.eq_refl) zero_82216 zero_82215 (S.nodes snap _ _ (at_position 266 Logic.eq_refl))). Qed.
Lemma zero_82213 : Store.acc 82213%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82288%num) (82213%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; true; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 267 Logic.eq_refl)) (S.nodes snap _ _ (at_position 268 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82212 : Store.acc 82212%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82212%num) (82214%num) (82213%num) (at_width snap 64 Logic.eq_refl) (at_width snap 65 Logic.eq_refl) zero_82214 zero_82213 (S.nodes snap _ _ (at_position 269 Logic.eq_refl))). Qed.
Lemma zero_82211 : Store.acc 82211%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82287%num) (82211%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 270 Logic.eq_refl)) (S.nodes snap _ _ (at_position 271 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82210 : Store.acc 82210%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82210%num) (82212%num) (82211%num) (at_width snap 66 Logic.eq_refl) (at_width snap 67 Logic.eq_refl) zero_82212 zero_82211 (S.nodes snap _ _ (at_position 272 Logic.eq_refl))). Qed.
Lemma zero_82209 : Store.acc 82209%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82286%num) (82209%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 273 Logic.eq_refl)) (S.nodes snap _ _ (at_position 274 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82208 : Store.acc 82208%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82208%num) (82210%num) (82209%num) (at_width snap 68 Logic.eq_refl) (at_width snap 69 Logic.eq_refl) zero_82210 zero_82209 (S.nodes snap _ _ (at_position 275 Logic.eq_refl))). Qed.
Lemma zero_82207 : Store.acc 82207%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82285%num) (82207%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 276 Logic.eq_refl)) (S.nodes snap _ _ (at_position 277 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82206 : Store.acc 82206%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82206%num) (82208%num) (82207%num) (at_width snap 70 Logic.eq_refl) (at_width snap 71 Logic.eq_refl) zero_82208 zero_82207 (S.nodes snap _ _ (at_position 278 Logic.eq_refl))). Qed.
Lemma zero_82205 : Store.acc 82205%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82284%num) (82205%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 279 Logic.eq_refl)) (S.nodes snap _ _ (at_position 280 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82204 : Store.acc 82204%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82204%num) (82206%num) (82205%num) (at_width snap 72 Logic.eq_refl) (at_width snap 73 Logic.eq_refl) zero_82206 zero_82205 (S.nodes snap _ _ (at_position 281 Logic.eq_refl))). Qed.
Lemma zero_82203 : Store.acc 82203%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82283%num) (82203%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 2 [:: true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 282 Logic.eq_refl)) (S.nodes snap _ _ (at_position 283 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82202 : Store.acc 82202%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82202%num) (82204%num) (82203%num) (at_width snap 74 Logic.eq_refl) (at_width snap 75 Logic.eq_refl) zero_82204 zero_82203 (S.nodes snap _ _ (at_position 284 Logic.eq_refl))). Qed.
Lemma zero_82201 : Store.acc 82201%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82282%num) (82201%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 285 Logic.eq_refl)) (S.nodes snap _ _ (at_position 286 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82200 : Store.acc 82200%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82200%num) (82202%num) (82201%num) (at_width snap 76 Logic.eq_refl) (at_width snap 77 Logic.eq_refl) zero_82202 zero_82201 (S.nodes snap _ _ (at_position 287 Logic.eq_refl))). Qed.
Lemma zero_82199 : Store.acc 82199%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82281%num) (82199%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 288 Logic.eq_refl)) (S.nodes snap _ _ (at_position 289 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82198 : Store.acc 82198%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82198%num) (82200%num) (82199%num) (at_width snap 78 Logic.eq_refl) (at_width snap 79 Logic.eq_refl) zero_82200 zero_82199 (S.nodes snap _ _ (at_position 290 Logic.eq_refl))). Qed.
Lemma zero_82197 : Store.acc 82197%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82280%num) (82197%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 291 Logic.eq_refl)) (S.nodes snap _ _ (at_position 292 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82196 : Store.acc 82196%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82196%num) (82198%num) (82197%num) (at_width snap 80 Logic.eq_refl) (at_width snap 81 Logic.eq_refl) zero_82198 zero_82197 (S.nodes snap _ _ (at_position 293 Logic.eq_refl))). Qed.
Lemma zero_82195 : Store.acc 82195%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82279%num) (82195%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 294 Logic.eq_refl)) (S.nodes snap _ _ (at_position 295 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82194 : Store.acc 82194%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82194%num) (82196%num) (82195%num) (at_width snap 82 Logic.eq_refl) (at_width snap 83 Logic.eq_refl) zero_82196 zero_82195 (S.nodes snap _ _ (at_position 296 Logic.eq_refl))). Qed.
Lemma zero_82193 : Store.acc 82193%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82278%num) (82193%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 6 [:: true; true; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 297 Logic.eq_refl)) (S.nodes snap _ _ (at_position 298 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82192 : Store.acc 82192%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82192%num) (82194%num) (82193%num) (at_width snap 84 Logic.eq_refl) (at_width snap 85 Logic.eq_refl) zero_82194 zero_82193 (S.nodes snap _ _ (at_position 299 Logic.eq_refl))). Qed.
Lemma zero_82191 : Store.acc 82191%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82277%num) (82191%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 300 Logic.eq_refl)) (S.nodes snap _ _ (at_position 301 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82190 : Store.acc 82190%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82190%num) (82192%num) (82191%num) (at_width snap 86 Logic.eq_refl) (at_width snap 87 Logic.eq_refl) zero_82192 zero_82191 (S.nodes snap _ _ (at_position 302 Logic.eq_refl))). Qed.
Lemma zero_82189 : Store.acc 82189%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82276%num) (82189%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 303 Logic.eq_refl)) (S.nodes snap _ _ (at_position 304 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82188 : Store.acc 82188%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82188%num) (82190%num) (82189%num) (at_width snap 88 Logic.eq_refl) (at_width snap 89 Logic.eq_refl) zero_82190 zero_82189 (S.nodes snap _ _ (at_position 305 Logic.eq_refl))). Qed.
Lemma zero_82187 : Store.acc 82187%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82275%num) (82187%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 4 [:: true; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 306 Logic.eq_refl)) (S.nodes snap _ _ (at_position 307 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82186 : Store.acc 82186%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82186%num) (82188%num) (82187%num) (at_width snap 90 Logic.eq_refl) (at_width snap 91 Logic.eq_refl) zero_82188 zero_82187 (S.nodes snap _ _ (at_position 308 Logic.eq_refl))). Qed.
Lemma zero_82185 : Store.acc 82185%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82274%num) (82185%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 7 [:: true; true; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 309 Logic.eq_refl)) (S.nodes snap _ _ (at_position 310 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82184 : Store.acc 82184%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82184%num) (82186%num) (82185%num) (at_width snap 92 Logic.eq_refl) (at_width snap 93 Logic.eq_refl) zero_82186 zero_82185 (S.nodes snap _ _ (at_position 311 Logic.eq_refl))). Qed.
Lemma zero_82183 : Store.acc 82183%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82273%num) (82183%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 21 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 312 Logic.eq_refl)) (S.nodes snap _ _ (at_position 313 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82182 : Store.acc 82182%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82182%num) (82184%num) (82183%num) (at_width snap 94 Logic.eq_refl) (at_width snap 95 Logic.eq_refl) zero_82184 zero_82183 (S.nodes snap _ _ (at_position 314 Logic.eq_refl))). Qed.
Lemma zero_82181 : Store.acc 82181%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82272%num) (82181%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 315 Logic.eq_refl)) (S.nodes snap _ _ (at_position 316 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82180 : Store.acc 82180%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82180%num) (82182%num) (82181%num) (at_width snap 96 Logic.eq_refl) (at_width snap 97 Logic.eq_refl) zero_82182 zero_82181 (S.nodes snap _ _ (at_position 317 Logic.eq_refl))). Qed.
Lemma zero_82179 : Store.acc 82179%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82271%num) (82179%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 318 Logic.eq_refl)) (S.nodes snap _ _ (at_position 319 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82178 : Store.acc 82178%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82178%num) (82180%num) (82179%num) (at_width snap 98 Logic.eq_refl) (at_width snap 99 Logic.eq_refl) zero_82180 zero_82179 (S.nodes snap _ _ (at_position 320 Logic.eq_refl))). Qed.
Lemma zero_82177 : Store.acc 82177%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82270%num) (82177%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 321 Logic.eq_refl)) (S.nodes snap _ _ (at_position 322 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82176 : Store.acc 82176%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82176%num) (82178%num) (82177%num) (at_width snap 100 Logic.eq_refl) (at_width snap 101 Logic.eq_refl) zero_82178 zero_82177 (S.nodes snap _ _ (at_position 323 Logic.eq_refl))). Qed.
Lemma zero_82175 : Store.acc 82175%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82269%num) (82175%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 324 Logic.eq_refl)) (S.nodes snap _ _ (at_position 325 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82174 : Store.acc 82174%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82174%num) (82176%num) (82175%num) (at_width snap 102 Logic.eq_refl) (at_width snap 103 Logic.eq_refl) zero_82176 zero_82175 (S.nodes snap _ _ (at_position 326 Logic.eq_refl))). Qed.
Lemma zero_82173 : Store.acc 82173%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82268%num) (82173%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 327 Logic.eq_refl)) (S.nodes snap _ _ (at_position 328 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82172 : Store.acc 82172%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82172%num) (82174%num) (82173%num) (at_width snap 104 Logic.eq_refl) (at_width snap 105 Logic.eq_refl) zero_82174 zero_82173 (S.nodes snap _ _ (at_position 329 Logic.eq_refl))). Qed.
Lemma zero_82171 : Store.acc 82171%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82267%num) (82171%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 330 Logic.eq_refl)) (S.nodes snap _ _ (at_position 331 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82170 : Store.acc 82170%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82170%num) (82172%num) (82171%num) (at_width snap 106 Logic.eq_refl) (at_width snap 107 Logic.eq_refl) zero_82172 zero_82171 (S.nodes snap _ _ (at_position 332 Logic.eq_refl))). Qed.
Lemma zero_82169 : Store.acc 82169%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82266%num) (82169%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; true; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 333 Logic.eq_refl)) (S.nodes snap _ _ (at_position 334 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82168 : Store.acc 82168%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82168%num) (82170%num) (82169%num) (at_width snap 108 Logic.eq_refl) (at_width snap 109 Logic.eq_refl) zero_82170 zero_82169 (S.nodes snap _ _ (at_position 335 Logic.eq_refl))). Qed.
Lemma zero_82167 : Store.acc 82167%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82265%num) (82167%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 336 Logic.eq_refl)) (S.nodes snap _ _ (at_position 337 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82166 : Store.acc 82166%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82166%num) (82168%num) (82167%num) (at_width snap 110 Logic.eq_refl) (at_width snap 111 Logic.eq_refl) zero_82168 zero_82167 (S.nodes snap _ _ (at_position 338 Logic.eq_refl))). Qed.
Lemma zero_82165 : Store.acc 82165%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82264%num) (82165%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 339 Logic.eq_refl)) (S.nodes snap _ _ (at_position 340 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82164 : Store.acc 82164%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82164%num) (82166%num) (82165%num) (at_width snap 112 Logic.eq_refl) (at_width snap 113 Logic.eq_refl) zero_82166 zero_82165 (S.nodes snap _ _ (at_position 341 Logic.eq_refl))). Qed.
Lemma zero_82163 : Store.acc 82163%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82263%num) (82163%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 342 Logic.eq_refl)) (S.nodes snap _ _ (at_position 343 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82162 : Store.acc 82162%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82162%num) (82164%num) (82163%num) (at_width snap 114 Logic.eq_refl) (at_width snap 115 Logic.eq_refl) zero_82164 zero_82163 (S.nodes snap _ _ (at_position 344 Logic.eq_refl))). Qed.
Lemma zero_82161 : Store.acc 82161%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82262%num) (82161%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 345 Logic.eq_refl)) (S.nodes snap _ _ (at_position 346 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82160 : Store.acc 82160%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82160%num) (82162%num) (82161%num) (at_width snap 116 Logic.eq_refl) (at_width snap 117 Logic.eq_refl) zero_82162 zero_82161 (S.nodes snap _ _ (at_position 347 Logic.eq_refl))). Qed.
Lemma zero_82159 : Store.acc 82159%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82261%num) (82159%num) (82034%num) 32 16 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 348 Logic.eq_refl)) (S.nodes snap _ _ (at_position 349 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82157 : Store.acc 82157%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82157%num) (82160%num) (82159%num) (at_width snap 118 Logic.eq_refl) (at_width snap 119 Logic.eq_refl) zero_82160 zero_82159 (S.nodes snap _ _ (at_position 350 Logic.eq_refl))). Qed.
Lemma zero_82152 : Store.acc 82152%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82152%num) (82158%num) (82157%num) (at_width snap 120 Logic.eq_refl) (at_width snap 121 Logic.eq_refl) zero_82158 zero_82157 (S.nodes snap _ _ (at_position 351 Logic.eq_refl))). Qed.
Lemma zero_82154 : Store.acc 82154%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82156%num) (82154%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 29 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 352 Logic.eq_refl)) (S.nodes snap _ _ (at_position 353 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82153 : Store.acc 82153%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82155%num) (82153%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 30 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 354 Logic.eq_refl)) (S.nodes snap _ _ (at_position 355 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82151 : Store.acc 82151%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82151%num) (82154%num) (82153%num) (at_width snap 122 Logic.eq_refl) (at_width snap 123 Logic.eq_refl) zero_82154 zero_82153 (S.nodes snap _ _ (at_position 356 Logic.eq_refl))). Qed.
Lemma zero_82113 : Store.acc 82113%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82113%num) (82152%num) (82151%num) (at_width snap 124 Logic.eq_refl) (at_width snap 125 Logic.eq_refl) zero_82152 zero_82151 (S.nodes snap _ _ (at_position 357 Logic.eq_refl))). Qed.
Lemma zero_82137 : Store.acc 82137%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82150%num) (82137%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 358 Logic.eq_refl)) (S.nodes snap _ _ (at_position 359 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82136 : Store.acc 82136%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82149%num) (82136%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 360 Logic.eq_refl)) (S.nodes snap _ _ (at_position 361 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82135 : Store.acc 82135%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82135%num) (82137%num) (82136%num) (at_width snap 126 Logic.eq_refl) (at_width snap 127 Logic.eq_refl) zero_82137 zero_82136 (S.nodes snap _ _ (at_position 362 Logic.eq_refl))). Qed.
Lemma zero_82134 : Store.acc 82134%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82148%num) (82134%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 363 Logic.eq_refl)) (S.nodes snap _ _ (at_position 364 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82133 : Store.acc 82133%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82133%num) (82135%num) (82134%num) (at_width snap 128 Logic.eq_refl) (at_width snap 129 Logic.eq_refl) zero_82135 zero_82134 (S.nodes snap _ _ (at_position 365 Logic.eq_refl))). Qed.
Lemma zero_82132 : Store.acc 82132%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82147%num) (82132%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 366 Logic.eq_refl)) (S.nodes snap _ _ (at_position 367 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82131 : Store.acc 82131%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82131%num) (82133%num) (82132%num) (at_width snap 130 Logic.eq_refl) (at_width snap 131 Logic.eq_refl) zero_82133 zero_82132 (S.nodes snap _ _ (at_position 368 Logic.eq_refl))). Qed.
Lemma zero_82130 : Store.acc 82130%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82146%num) (82130%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 369 Logic.eq_refl)) (S.nodes snap _ _ (at_position 370 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82129 : Store.acc 82129%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82129%num) (82131%num) (82130%num) (at_width snap 132 Logic.eq_refl) (at_width snap 133 Logic.eq_refl) zero_82131 zero_82130 (S.nodes snap _ _ (at_position 371 Logic.eq_refl))). Qed.
Lemma zero_82128 : Store.acc 82128%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82145%num) (82128%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 372 Logic.eq_refl)) (S.nodes snap _ _ (at_position 373 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82127 : Store.acc 82127%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82127%num) (82129%num) (82128%num) (at_width snap 134 Logic.eq_refl) (at_width snap 135 Logic.eq_refl) zero_82129 zero_82128 (S.nodes snap _ _ (at_position 374 Logic.eq_refl))). Qed.
Lemma zero_82126 : Store.acc 82126%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82144%num) (82126%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 375 Logic.eq_refl)) (S.nodes snap _ _ (at_position 376 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82125 : Store.acc 82125%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82125%num) (82127%num) (82126%num) (at_width snap 136 Logic.eq_refl) (at_width snap 137 Logic.eq_refl) zero_82127 zero_82126 (S.nodes snap _ _ (at_position 377 Logic.eq_refl))). Qed.
Lemma zero_82124 : Store.acc 82124%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82143%num) (82124%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 378 Logic.eq_refl)) (S.nodes snap _ _ (at_position 379 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82123 : Store.acc 82123%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82123%num) (82125%num) (82124%num) (at_width snap 138 Logic.eq_refl) (at_width snap 139 Logic.eq_refl) zero_82125 zero_82124 (S.nodes snap _ _ (at_position 380 Logic.eq_refl))). Qed.
Lemma zero_82122 : Store.acc 82122%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82142%num) (82122%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 381 Logic.eq_refl)) (S.nodes snap _ _ (at_position 382 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82121 : Store.acc 82121%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82121%num) (82123%num) (82122%num) (at_width snap 140 Logic.eq_refl) (at_width snap 141 Logic.eq_refl) zero_82123 zero_82122 (S.nodes snap _ _ (at_position 383 Logic.eq_refl))). Qed.
Lemma zero_82120 : Store.acc 82120%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82141%num) (82120%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 384 Logic.eq_refl)) (S.nodes snap _ _ (at_position 385 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82119 : Store.acc 82119%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82119%num) (82121%num) (82120%num) (at_width snap 142 Logic.eq_refl) (at_width snap 143 Logic.eq_refl) zero_82121 zero_82120 (S.nodes snap _ _ (at_position 386 Logic.eq_refl))). Qed.
Lemma zero_82118 : Store.acc 82118%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82140%num) (82118%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 387 Logic.eq_refl)) (S.nodes snap _ _ (at_position 388 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82117 : Store.acc 82117%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82117%num) (82119%num) (82118%num) (at_width snap 144 Logic.eq_refl) (at_width snap 145 Logic.eq_refl) zero_82119 zero_82118 (S.nodes snap _ _ (at_position 389 Logic.eq_refl))). Qed.
Lemma zero_82116 : Store.acc 82116%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82139%num) (82116%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 390 Logic.eq_refl)) (S.nodes snap _ _ (at_position 391 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82115 : Store.acc 82115%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82115%num) (82117%num) (82116%num) (at_width snap 146 Logic.eq_refl) (at_width snap 147 Logic.eq_refl) zero_82117 zero_82116 (S.nodes snap _ _ (at_position 392 Logic.eq_refl))). Qed.
Lemma zero_82114 : Store.acc 82114%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82138%num) (82114%num) (82034%num) 32 16 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 393 Logic.eq_refl)) (S.nodes snap _ _ (at_position 394 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82112 : Store.acc 82112%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82112%num) (82115%num) (82114%num) (at_width snap 148 Logic.eq_refl) (at_width snap 149 Logic.eq_refl) zero_82115 zero_82114 (S.nodes snap _ _ (at_position 395 Logic.eq_refl))). Qed.
Lemma zero_81966 : Store.acc 81966%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81966%num) (82113%num) (82112%num) (at_width snap 150 Logic.eq_refl) (at_width snap 151 Logic.eq_refl) zero_82113 zero_82112 (S.nodes snap _ _ (at_position 396 Logic.eq_refl))). Qed.
Lemma zero_82109 : Store.acc 82109%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82111%num) (82109%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 397 Logic.eq_refl)) (S.nodes snap _ _ (at_position 398 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82032 : Store.acc 82032%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82032%num) (82109%num) (82108%num) (at_width snap 152 Logic.eq_refl) (at_width snap 153 Logic.eq_refl) (or_introl zero_82109) (S.nodes snap _ _ (at_position 401 Logic.eq_refl))). Qed.
Lemma zero_82031 : Store.acc 82031%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82107%num) (82031%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 402 Logic.eq_refl)) (S.nodes snap _ _ (at_position 403 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82030 : Store.acc 82030%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82030%num) (82032%num) (82031%num) (at_width snap 154 Logic.eq_refl) (at_width snap 155 Logic.eq_refl) zero_82032 zero_82031 (S.nodes snap _ _ (at_position 404 Logic.eq_refl))). Qed.
Lemma zero_82029 : Store.acc 82029%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82106%num) (82029%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 405 Logic.eq_refl)) (S.nodes snap _ _ (at_position 406 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82028 : Store.acc 82028%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82028%num) (82030%num) (82029%num) (at_width snap 156 Logic.eq_refl) (at_width snap 157 Logic.eq_refl) zero_82030 zero_82029 (S.nodes snap _ _ (at_position 407 Logic.eq_refl))). Qed.
Lemma zero_82027 : Store.acc 82027%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82105%num) (82027%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 408 Logic.eq_refl)) (S.nodes snap _ _ (at_position 409 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82026 : Store.acc 82026%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82026%num) (82028%num) (82027%num) (at_width snap 158 Logic.eq_refl) (at_width snap 159 Logic.eq_refl) zero_82028 zero_82027 (S.nodes snap _ _ (at_position 410 Logic.eq_refl))). Qed.
Lemma zero_82025 : Store.acc 82025%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82104%num) (82025%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 411 Logic.eq_refl)) (S.nodes snap _ _ (at_position 412 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82024 : Store.acc 82024%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82024%num) (82026%num) (82025%num) (at_width snap 160 Logic.eq_refl) (at_width snap 161 Logic.eq_refl) zero_82026 zero_82025 (S.nodes snap _ _ (at_position 413 Logic.eq_refl))). Qed.
Lemma zero_82023 : Store.acc 82023%num s=[::false].
Proof. exact (and_false_literal choices phase [::] te s (82023%num) (82102%num) (at_width snap 162 Logic.eq_refl) (S.nodes snap _ _ (at_position 416 Logic.eq_refl))). Qed.
Lemma zero_82022 : Store.acc 82022%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82022%num) (82024%num) (82023%num) (at_width snap 163 Logic.eq_refl) (at_width snap 164 Logic.eq_refl) zero_82024 zero_82023 (S.nodes snap _ _ (at_position 417 Logic.eq_refl))). Qed.
Lemma zero_82098:Store.acc 82098%num s=[::false].
Proof.
 have [T V]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te s 82100%num 82034%num 11 7 (S.nodes snap _ _ (at_position 420 Logic.eq_refl)).
 have Field:Store.acc 82100%num s=zeros 5.
 { rewrite V /NBitsDef.extract -(low_low _ (Logic.eq_refl true:12<=16)) instruction_low. reflexivity. }
 have [_ W]:=node_legacy _ _ _ _ _ 82098%num
  (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T 82100%num) (@Econst VarOrder.T (Fuint 1) [::false]))
  (S.nodes snap _ _ (at_position 421 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn [L.type_of_fexpr] in W.
 by rewrite W T Field.
Qed.
Lemma zero_82021 : Store.acc 82021%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82021%num) (82099%num) (82098%num) (at_width snap 165 Logic.eq_refl) (at_width snap 166 Logic.eq_refl) (or_intror zero_82098) (S.nodes snap _ _ (at_position 422 Logic.eq_refl))). Qed.
Lemma zero_82020 : Store.acc 82020%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82020%num) (82022%num) (82021%num) (at_width snap 167 Logic.eq_refl) (at_width snap 168 Logic.eq_refl) zero_82022 zero_82021 (S.nodes snap _ _ (at_position 423 Logic.eq_refl))). Qed.
Lemma zero_82095 : Store.acc 82095%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82097%num) (82095%num) (82034%num) 32 16 16 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 424 Logic.eq_refl)) (S.nodes snap _ _ (at_position 425 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82019 : Store.acc 82019%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82019%num) (82095%num) (82094%num) (at_width snap 169 Logic.eq_refl) (at_width snap 170 Logic.eq_refl) (or_introl zero_82095) (S.nodes snap _ _ (at_position 428 Logic.eq_refl))). Qed.
Lemma zero_82018 : Store.acc 82018%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82018%num) (82020%num) (82019%num) (at_width snap 171 Logic.eq_refl) (at_width snap 172 Logic.eq_refl) zero_82020 zero_82019 (S.nodes snap _ _ (at_position 429 Logic.eq_refl))). Qed.
Lemma zero_82017 : Store.acc 82017%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82093%num) (82017%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 430 Logic.eq_refl)) (S.nodes snap _ _ (at_position 431 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82016 : Store.acc 82016%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82016%num) (82018%num) (82017%num) (at_width snap 173 Logic.eq_refl) (at_width snap 174 Logic.eq_refl) zero_82018 zero_82017 (S.nodes snap _ _ (at_position 432 Logic.eq_refl))). Qed.
Lemma zero_82015 : Store.acc 82015%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82092%num) (82015%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 433 Logic.eq_refl)) (S.nodes snap _ _ (at_position 434 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82014 : Store.acc 82014%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82014%num) (82016%num) (82015%num) (at_width snap 175 Logic.eq_refl) (at_width snap 176 Logic.eq_refl) zero_82016 zero_82015 (S.nodes snap _ _ (at_position 435 Logic.eq_refl))). Qed.
Lemma zero_82013 : Store.acc 82013%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82091%num) (82013%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 436 Logic.eq_refl)) (S.nodes snap _ _ (at_position 437 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82012 : Store.acc 82012%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82012%num) (82014%num) (82013%num) (at_width snap 177 Logic.eq_refl) (at_width snap 178 Logic.eq_refl) zero_82014 zero_82013 (S.nodes snap _ _ (at_position 438 Logic.eq_refl))). Qed.
Lemma zero_82083 : Store.acc 82083%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82090%num) (82083%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 439 Logic.eq_refl)) (S.nodes snap _ _ (at_position 440 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82011 : Store.acc 82011%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82011%num) (82083%num) (82082%num) (at_width snap 179 Logic.eq_refl) (at_width snap 180 Logic.eq_refl) (or_introl zero_82083) (S.nodes snap _ _ (at_position 448 Logic.eq_refl))). Qed.
Lemma zero_82010 : Store.acc 82010%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82010%num) (82012%num) (82011%num) (at_width snap 181 Logic.eq_refl) (at_width snap 182 Logic.eq_refl) zero_82012 zero_82011 (S.nodes snap _ _ (at_position 449 Logic.eq_refl))). Qed.
Lemma zero_82079 : Store.acc 82079%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82081%num) (82079%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 450 Logic.eq_refl)) (S.nodes snap _ _ (at_position 451 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82009 : Store.acc 82009%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82009%num) (82079%num) (82078%num) (at_width snap 183 Logic.eq_refl) (at_width snap 184 Logic.eq_refl) (or_introl zero_82079) (S.nodes snap _ _ (at_position 454 Logic.eq_refl))). Qed.
Lemma zero_82008 : Store.acc 82008%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82008%num) (82010%num) (82009%num) (at_width snap 185 Logic.eq_refl) (at_width snap 186 Logic.eq_refl) zero_82010 zero_82009 (S.nodes snap _ _ (at_position 455 Logic.eq_refl))). Qed.
Lemma zero_82073 : Store.acc 82073%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82077%num) (82073%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 456 Logic.eq_refl)) (S.nodes snap _ _ (at_position 457 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82007 : Store.acc 82007%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82007%num) (82073%num) (82072%num) (at_width snap 187 Logic.eq_refl) (at_width snap 188 Logic.eq_refl) (or_introl zero_82073) (S.nodes snap _ _ (at_position 462 Logic.eq_refl))). Qed.
Lemma zero_82006 : Store.acc 82006%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82006%num) (82008%num) (82007%num) (at_width snap 189 Logic.eq_refl) (at_width snap 190 Logic.eq_refl) zero_82008 zero_82007 (S.nodes snap _ _ (at_position 463 Logic.eq_refl))). Qed.
Lemma zero_82069 : Store.acc 82069%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82071%num) (82069%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: false] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 464 Logic.eq_refl)) (S.nodes snap _ _ (at_position 465 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82005 : Store.acc 82005%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (82005%num) (82069%num) (82068%num) (at_width snap 191 Logic.eq_refl) (at_width snap 192 Logic.eq_refl) (or_introl zero_82069) (S.nodes snap _ _ (at_position 468 Logic.eq_refl))). Qed.
Lemma zero_82004 : Store.acc 82004%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82004%num) (82006%num) (82005%num) (at_width snap 193 Logic.eq_refl) (at_width snap 194 Logic.eq_refl) zero_82006 zero_82005 (S.nodes snap _ _ (at_position 469 Logic.eq_refl))). Qed.
Lemma zero_82066 : Store.acc 82066%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82067%num) (82066%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 2 [:: false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 470 Logic.eq_refl)) (S.nodes snap _ _ (at_position 471 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82003 : Store.acc 82003%num s=[::false].
Proof. have [_ Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (at_position 472 Logic.eq_refl)) Logic.eq_refl. change (Store.acc 82003%num s = C.fit (L.type_of_fexpr (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82066%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) (C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82066%num) (@Econst VarOrder.T (Fuint 1) [::true])) s te)) in Val. have W:TE.vtyp 82066%num te = Fuint 1 := (at_width snap 195 Logic.eq_refl). rewrite value_binary value_literal value_ref zero_82066 in Val. cbn [L.type_of_fexpr] in Val. rewrite W in Val. exact Val. Qed.
Lemma zero_82002 : Store.acc 82002%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82002%num) (82004%num) (82003%num) (at_width snap 196 Logic.eq_refl) (at_width snap 197 Logic.eq_refl) zero_82004 zero_82003 (S.nodes snap _ _ (at_position 473 Logic.eq_refl))). Qed.
Lemma zero_82064 : Store.acc 82064%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82065%num) (82064%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 474 Logic.eq_refl)) (S.nodes snap _ _ (at_position 475 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_82001 : Store.acc 82001%num s=[::false].
Proof. have [_ Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (at_position 476 Logic.eq_refl)) Logic.eq_refl. change (Store.acc 82001%num s = C.fit (L.type_of_fexpr (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82064%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) (C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82064%num) (@Econst VarOrder.T (Fuint 1) [::true])) s te)) in Val. have W:TE.vtyp 82064%num te = Fuint 1 := (at_width snap 198 Logic.eq_refl). rewrite value_binary value_literal value_ref zero_82064 in Val. cbn [L.type_of_fexpr] in Val. rewrite W in Val. exact Val. Qed.
Lemma zero_82000 : Store.acc 82000%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (82000%num) (82002%num) (82001%num) (at_width snap 199 Logic.eq_refl) (at_width snap 200 Logic.eq_refl) zero_82002 zero_82001 (S.nodes snap _ _ (at_position 477 Logic.eq_refl))). Qed.
Lemma zero_82062 : Store.acc 82062%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82063%num) (82062%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 478 Logic.eq_refl)) (S.nodes snap _ _ (at_position 479 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81999 : Store.acc 81999%num s=[::false].
Proof. have [_ Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (at_position 480 Logic.eq_refl)) Logic.eq_refl. change (Store.acc 81999%num s = C.fit (L.type_of_fexpr (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82062%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) (C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82062%num) (@Econst VarOrder.T (Fuint 1) [::true])) s te)) in Val. have W:TE.vtyp 82062%num te = Fuint 1 := (at_width snap 201 Logic.eq_refl). rewrite value_binary value_literal value_ref zero_82062 in Val. cbn [L.type_of_fexpr] in Val. rewrite W in Val. exact Val. Qed.
Lemma zero_81998 : Store.acc 81998%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81998%num) (82000%num) (81999%num) (at_width snap 202 Logic.eq_refl) (at_width snap 203 Logic.eq_refl) zero_82000 zero_81999 (S.nodes snap _ _ (at_position 481 Logic.eq_refl))). Qed.
Lemma zero_81997 : Store.acc 81997%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82061%num) (81997%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 482 Logic.eq_refl)) (S.nodes snap _ _ (at_position 483 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81996 : Store.acc 81996%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81996%num) (81998%num) (81997%num) (at_width snap 204 Logic.eq_refl) (at_width snap 205 Logic.eq_refl) zero_81998 zero_81997 (S.nodes snap _ _ (at_position 484 Logic.eq_refl))). Qed.
Lemma zero_82057:Store.acc 82057%num s=[::false].
Proof.
 have [T V]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te s 82059%num 82034%num 6 2 (S.nodes snap _ _ (at_position 487 Logic.eq_refl)).
 have Field:Store.acc 82059%num s=zeros 5.
 { rewrite V /NBitsDef.extract -(low_low _ (Logic.eq_refl true:7<=16)) instruction_low. reflexivity. }
 have [_ W]:=node_legacy _ _ _ _ _ 82057%num
  (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T 82059%num) (@Econst VarOrder.T (Fuint 1) [::false]))
  (S.nodes snap _ _ (at_position 488 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn [L.type_of_fexpr] in W.
 by rewrite W T Field.
Qed.
Lemma zero_81995 : Store.acc 81995%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (81995%num) (82058%num) (82057%num) (at_width snap 206 Logic.eq_refl) (at_width snap 207 Logic.eq_refl) (or_intror zero_82057) (S.nodes snap _ _ (at_position 489 Logic.eq_refl))). Qed.
Lemma zero_81994 : Store.acc 81994%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81994%num) (81996%num) (81995%num) (at_width snap 208 Logic.eq_refl) (at_width snap 209 Logic.eq_refl) zero_81996 zero_81995 (S.nodes snap _ _ (at_position 490 Logic.eq_refl))). Qed.
Lemma zero_82054 : Store.acc 82054%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82056%num) (82054%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 491 Logic.eq_refl)) (S.nodes snap _ _ (at_position 492 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81993 : Store.acc 81993%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (81993%num) (82054%num) (82053%num) (at_width snap 210 Logic.eq_refl) (at_width snap 211 Logic.eq_refl) (or_introl zero_82054) (S.nodes snap _ _ (at_position 495 Logic.eq_refl))). Qed.
Lemma zero_81992 : Store.acc 81992%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81992%num) (81994%num) (81993%num) (at_width snap 212 Logic.eq_refl) (at_width snap 213 Logic.eq_refl) zero_81994 zero_81993 (S.nodes snap _ _ (at_position 496 Logic.eq_refl))). Qed.
Lemma zero_81991 : Store.acc 81991%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82052%num) (81991%num) (82034%num) 32 16 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 497 Logic.eq_refl)) (S.nodes snap _ _ (at_position 498 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81990 : Store.acc 81990%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81990%num) (81992%num) (81991%num) (at_width snap 214 Logic.eq_refl) (at_width snap 215 Logic.eq_refl) zero_81992 zero_81991 (S.nodes snap _ _ (at_position 499 Logic.eq_refl))). Qed.
Lemma zero_81989 : Store.acc 81989%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82051%num) (81989%num) (82034%num) 32 16 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 500 Logic.eq_refl)) (S.nodes snap _ _ (at_position 501 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81988 : Store.acc 81988%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81988%num) (81990%num) (81989%num) (at_width snap 216 Logic.eq_refl) (at_width snap 217 Logic.eq_refl) zero_81990 zero_81989 (S.nodes snap _ _ (at_position 502 Logic.eq_refl))). Qed.
Lemma zero_81987 : Store.acc 81987%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82050%num) (81987%num) (82034%num) 32 16 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 503 Logic.eq_refl)) (S.nodes snap _ _ (at_position 504 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81986 : Store.acc 81986%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81986%num) (81988%num) (81987%num) (at_width snap 218 Logic.eq_refl) (at_width snap 219 Logic.eq_refl) zero_81988 zero_81987 (S.nodes snap _ _ (at_position 505 Logic.eq_refl))). Qed.
Lemma zero_81985 : Store.acc 81985%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82049%num) (81985%num) (82034%num) 32 16 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 506 Logic.eq_refl)) (S.nodes snap _ _ (at_position 507 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81984 : Store.acc 81984%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81984%num) (81986%num) (81985%num) (at_width snap 220 Logic.eq_refl) (at_width snap 221 Logic.eq_refl) zero_81986 zero_81985 (S.nodes snap _ _ (at_position 508 Logic.eq_refl))). Qed.
Lemma zero_81983 : Store.acc 81983%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82048%num) (81983%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] 1 [:: true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 509 Logic.eq_refl)) (S.nodes snap _ _ (at_position 510 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81982 : Store.acc 81982%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81982%num) (81984%num) (81983%num) (at_width snap 222 Logic.eq_refl) (at_width snap 223 Logic.eq_refl) zero_81984 zero_81983 (S.nodes snap _ _ (at_position 511 Logic.eq_refl))). Qed.
Lemma zero_81981 : Store.acc 81981%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82047%num) (81981%num) (82034%num) 32 16 16 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 512 Logic.eq_refl)) (S.nodes snap _ _ (at_position 513 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81980 : Store.acc 81980%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81980%num) (81982%num) (81981%num) (at_width snap 224 Logic.eq_refl) (at_width snap 225 Logic.eq_refl) zero_81982 zero_81981 (S.nodes snap _ _ (at_position 514 Logic.eq_refl))). Qed.
Lemma zero_82044 : Store.acc 82044%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82046%num) (82044%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 515 Logic.eq_refl)) (S.nodes snap _ _ (at_position 516 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81979 : Store.acc 81979%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (81979%num) (82044%num) (82043%num) (at_width snap 226 Logic.eq_refl) (at_width snap 227 Logic.eq_refl) (or_introl zero_82044) (S.nodes snap _ _ (at_position 519 Logic.eq_refl))). Qed.
Lemma zero_81978 : Store.acc 81978%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81978%num) (81980%num) (81979%num) (at_width snap 228 Logic.eq_refl) (at_width snap 229 Logic.eq_refl) zero_81980 zero_81979 (S.nodes snap _ _ (at_position 520 Logic.eq_refl))). Qed.
Lemma zero_81977 : Store.acc 81977%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82042%num) (81977%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 521 Logic.eq_refl)) (S.nodes snap _ _ (at_position 522 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81976 : Store.acc 81976%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81976%num) (81978%num) (81977%num) (at_width snap 230 Logic.eq_refl) (at_width snap 231 Logic.eq_refl) zero_81978 zero_81977 (S.nodes snap _ _ (at_position 523 Logic.eq_refl))). Qed.
Lemma zero_81975 : Store.acc 81975%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82041%num) (81975%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 524 Logic.eq_refl)) (S.nodes snap _ _ (at_position 525 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81974 : Store.acc 81974%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81974%num) (81976%num) (81975%num) (at_width snap 232 Logic.eq_refl) (at_width snap 233 Logic.eq_refl) zero_81976 zero_81975 (S.nodes snap _ _ (at_position 526 Logic.eq_refl))). Qed.
Lemma zero_81973 : Store.acc 81973%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82040%num) (81973%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 527 Logic.eq_refl)) (S.nodes snap _ _ (at_position 528 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81972 : Store.acc 81972%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81972%num) (81974%num) (81973%num) (at_width snap 234 Logic.eq_refl) (at_width snap 235 Logic.eq_refl) zero_81974 zero_81973 (S.nodes snap _ _ (at_position 529 Logic.eq_refl))). Qed.
Lemma zero_82037 : Store.acc 82037%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82039%num) (82037%num) (82034%num) 32 16 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 14 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 530 Logic.eq_refl)) (S.nodes snap _ _ (at_position 531 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81971 : Store.acc 81971%num s=[::false].
Proof. exact (and_zero choices phase [::] te s (81971%num) (82037%num) (82036%num) (at_width snap 236 Logic.eq_refl) (at_width snap 237 Logic.eq_refl) (or_introl zero_82037) (S.nodes snap _ _ (at_position 534 Logic.eq_refl))). Qed.
Lemma zero_81970 : Store.acc 81970%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81970%num) (81972%num) (81971%num) (at_width snap 238 Logic.eq_refl) (at_width snap 239 Logic.eq_refl) zero_81972 zero_81971 (S.nodes snap _ _ (at_position 535 Logic.eq_refl))). Qed.
Lemma zero_81969 : Store.acc 81969%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82035%num) (81969%num) (82034%num) 32 16 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 536 Logic.eq_refl)) (S.nodes snap _ _ (at_position 537 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81968 : Store.acc 81968%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81968%num) (81970%num) (81969%num) (at_width snap 240 Logic.eq_refl) (at_width snap 241 Logic.eq_refl) zero_81970 zero_81969 (S.nodes snap _ _ (at_position 538 Logic.eq_refl))). Qed.
Lemma zero_81967 : Store.acc 81967%num s=[::false].
Proof. exact (actual_masked_mismatch_low choices phase [::] te s (82033%num) (81967%num) (82034%num) 32 16 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] PCOriginMask.jr0 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 539 Logic.eq_refl)) (S.nodes snap _ _ (at_position 540 Logic.eq_refl)) instruction_low Logic.eq_refl). Qed.
Lemma zero_81965 : Store.acc 81965%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81965%num) (81968%num) (81967%num) (at_width snap 242 Logic.eq_refl) (at_width snap 243 Logic.eq_refl) zero_81968 zero_81967 (S.nodes snap _ _ (at_position 541 Logic.eq_refl))). Qed.
Lemma zero_81439 : Store.acc 81439%num s=[::false].
Proof. exact (or_zero choices phase [::] te s (81439%num) (81966%num) (81965%num) (at_width snap 244 Logic.eq_refl) (at_width snap 245 Logic.eq_refl) zero_81966 zero_81965 (S.nodes snap _ _ (at_position 542 Logic.eq_refl))). Qed.
End Runtime.
Definition allowed (s:Store.t):=low 16 (Store.acc 82681%num s)<>PCOriginMask.jr0.
Lemma guard choices inputs start:
 ProtocolRun.initial_run choices inputs start ->lo_assumptions_along choices inputs ->
 CSRPortFrontendReplay.CSRPortFrontendReplay.check choices start inputs allowed.
Proof.
 move=> Init Along prefix suffix previous sample states v Whole Run Valid Reset.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Pos:0 < size (rcons prefix sample) by rewrite size_rcons.
 have Hit:=CSRPortFrontendGate.CSRPortFrontendGate.predicate choices inputs start _ suffix states _ _ _
     Snap Init Along Whole Pos Run Valid Reset.
 move=> Op. by rewrite (zero_81439 Snap Op) in Hit.
Qed.
Lemma inherited choices inputs start:
 ProtocolRun.initial_run choices inputs start ->lo_assumptions_along choices inputs ->
 forall pre path final rest,
 samples inputs=cat path rest ->logged choices start path final pre ->
 CSRPortFrontendReplay.CSRPortFrontendReplay.conforms allowed (NutFixed.RFPortJointPCFetch.RFJointPCFetch.walk pre).
Proof.
 move=> Init Along pre. induction pre as [|a tail IH];move=> path final rest Cut Log;first exact Logic.I.
 have [p [prev [i [v [Tail [A [Path EX]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 subst path a.
 have Left:samples inputs=cat p (i::rest) by rewrite Cut -cats1 -catA.
 have Corr:=proj1 (RFJointPCFetch.replay _ _ _ _ Init _ _ _ _ _ v Tail).
 have Older:=IH _ _ _ Left Tail.
 have Size:=RFJointPC.length _ _ _ _ _ Tail.
 cbn [NutFixed.RFPortJointPCFetch.RFJointPCFetch.walk]. rewrite -Size.
 exact (CSRPortFrontendReplay.CSRPortFrontendReplay.step choices start inputs allowed
   (guard _ _ _ Init Along) p rest _ _ _ v (NutFixed.RFPortJointPCFetch.RFJointPCFetch.walk tail) Cut
   (CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Log) Corr Older).
Qed.
Theorem selected choices inputs start prefix final rest x past:
 ProtocolRun.initial_run choices inputs start ->lo_assumptions_along choices inputs ->
 samples inputs=cat prefix rest ->
 logged choices start prefix final (x::past) ->is_zero (Store.acc 7680%num x)=false ->
 low 16 (Store.acc 76035%num x)<>PCOriginMask.jr0.
Proof.
 move=> Init Along Cut Log On.
 have [issue [f [pkt [n [src [[_ [_ [_ [pre [post [Eq At]]]]]] [_ Word]]]]]]]:=
    CSRPortPCReadyOrigin.CSRPortPCReadyOrigin.actual _ _ _ _ _ _ _ Init Log On.
 rewrite Eq in Log.
 have Path:cat (x::rcons post pkt) pre=x::(post++pkt::pre).
 { change (x::(rcons post pkt ++ pre)=x::(post++pkt::pre)). by rewrite -cats1 -catA. }
 rewrite -Path in Log.
 have [p [st [t [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix
   choices inputs start pre (x::rcons post pkt) prefix final rest Cut Log.
 have Ok:=inherited _ _ _ Init Along _ _ _ _ Left Old.
 rewrite At in Ok.
 rewrite Word fit_uint_low (low_low _ (Logic.eq_refl true:16<=64)).
 exact Ok.
Qed.
End PCNoJR.
Module PCPlusBoundary.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCSumWidth.CSRPortPCSumWidth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* In unsigned coordinates an increment can invalidate a sign extension
   only at the positive 39-bit edge.  The wrap across address zero is safe. *)
Definition extend39 (a:Z) : Z:=
 if Z.ltb a 274877906944 then a else (a+18446743523953737728)%Z.
Definition safe (a d:Z):=(a<274877906944 -> a+d<274877906944)%Z.
Lemma arithmetic a d:
 (0<=a<549755813888)%Z -> (0<=d<=4)%Z ->
 (((extend39 a+d) mod 18446744073709551616)%Z=extend39 ((a+d) mod 549755813888)%Z <->
  safe a d).
Proof.
 move=> H D. rewrite /extend39 /safe.
 case E:(Z.ltb a 274877906944).
 - apply Z.ltb_lt in E.
   rewrite (Z.mod_small (a+d) 18446744073709551616 ltac:(lia))
     (Z.mod_small (a+d) 549755813888 ltac:(lia)).
   case K:(Z.ltb (a+d) 274877906944); [apply Z.ltb_lt in K|apply Z.ltb_ge in K];lia.
 apply Z.ltb_ge in E.
 case K:(Z.ltb (a+d) 549755813888).
 - apply Z.ltb_lt in K.
   rewrite (Z.mod_small (a+18446743523953737728+d) 18446744073709551616 ltac:(lia))
     (Z.mod_small (a+d) 549755813888 ltac:(lia)).
   have B:Z.ltb (a+d) 274877906944=false by apply Z.ltb_ge;lia.
   rewrite B. lia.
 apply Z.ltb_ge in K.
 have P:((a+d) mod 549755813888= a+d-549755813888)%Z.
 { symmetry. apply Z.mod_unique with 1%Z;[left;lia|lia]. }
 have Q:((a+18446743523953737728+d) mod 18446744073709551616= a+d-549755813888)%Z.
 { symmetry. apply Z.mod_unique with 1%Z;[left;lia|lia]. }
 have B:Z.ltb (a+d-549755813888) 274877906944=true by apply Z.ltb_lt;lia.
 rewrite P Q B. lia.
Qed.
Lemma image p:size p= 39 ->to_Zpos (pc p)=extend39 (to_Zpos p).
Proof.
 move=> W.
 have Bit n b:C.fit (Fuint 1) (NBitsDef.extract n n b)=NBitsDef.extract n n b.
 { apply fit_at_width. by rewrite size_extract subnn. }
 have Sign:CommitPCContract.CommitPCContract.pc_sign_bit p=[::msb p].
 { rewrite /CommitPCContract.CommitPCContract.pc_sign_bit !Bit.
   have Eq:NBitsDef.extract 38 38 p=[::msb p].
   { change (high 1 (low 39 p)=[::msb p]). by rewrite -{1}W low_size high1_msb. }
   by rewrite Eq. }
 have High:=@msb1_to_Zpos_bounded p ltac:(by rewrite W).
 rewrite W in High. change (msb p=true <-> (274877906944<=to_Zpos p)%Z) in High.
 have Pad b:C.fit (Fuint 25) (nseq 25 b)=nseq 25 b.
 { apply fit_at_width. by rewrite size_nseq. }
 have Full b:C.fit (Fuint 64) (p++nseq 25 b)=p++nseq 25 b.
 { apply fit_at_width. by rewrite size_cat W size_nseq. }
 rewrite /pc /CommitPCContract.CommitPCContract.pc_sign_extension39 Sign /extend39.
 case H:(msb p).
 - have K:Z.ltb (to_Zpos p) 274877906944=false by apply Z.ltb_ge;exact (proj1 High H).
   rewrite K.
   change (to_Zpos (C.fit (Fuint 64) (p++C.fit (Fuint 25) (nseq 25 true)))=
       (to_Zpos p+18446743523953737728)%Z).
   rewrite Pad Full to_Zpos_cat W. reflexivity.
 have K:Z.ltb (to_Zpos p) 274877906944=true.
 { apply Z.ltb_lt. apply Z.nle_gt. move=> B. have On:=proj2 High B. by rewrite H in On. }
 rewrite K.
 change (to_Zpos (C.fit (Fuint 64) (p++C.fit (Fuint 25) (nseq 25 false)))=to_Zpos p).
 have V:to_Zpos (nseq 25 false)=0%Z by reflexivity.
 by rewrite Pad Full to_Zpos_cat V Z.mul_0_l Z.add_0_r.
Qed.
Definition bound u:=safe (to_Zpos (low 39 (Store.acc 19147%num u)))
 (to_Zpos (PCPortReference.PCPortReference.inc u)).
Theorem criterion u p:size p= 39 ->Store.acc 19147%num u=pc p ->
 (canonical (CSRPortPCSequential.CSRPortPCSequential.advance u) <-> bound u).
Proof.
 move=> W Base.
 pose d:=PCPortReference.PCPortReference.inc u.
 pose q:=C.fit (Fuint 64) (LoFirrtl.addB_ext (pc p) d).
 have D:(0<=to_Zpos d<=4)%Z.
 { rewrite /d /PCPortReference.PCPortReference.inc.
   case:(is_zero (Store.acc 19533%num u));[change (0<=2<=4)%Z|change (0<=4<=4)%Z];lia. }
 have N:=to_Zpos_bounded p. rewrite W in N.
 have Span:(0<=to_Zpos p<549755813888)%Z by split;[apply to_Zpos_ge0|exact N].
 have Wide:size q= 64 by rewrite /q fit_uint_low size_low.
 have Top:to_Zpos q=((extend39 (to_Zpos p)+to_Zpos d) mod 18446744073709551616)%Z.
 { by rewrite /q fit_uint_low -(to_Zpos_mod_pow2 _ 64) LoFirrtl.to_Zpos_addB_ext (image _ W). }
 have Bottom:to_Zpos (low 39 q)=((to_Zpos p+to_Zpos d) mod 549755813888)%Z.
 { rewrite /q fit_uint_low (low_low _ (Logic.eq_refl true:39<=64)).
   have Reduce:low 39 (pc p)=low 39 p by rewrite (keep p W) -W low_size.
   by rewrite (plus _ _ d d Reduce Logic.eq_refl) -(to_Zpos_mod_pow2 _ 39) LoFirrtl.to_Zpos_addB_ext. }
 rewrite /bound /CSRPortPCSequential.CSRPortPCSequential.advance Base (keep _ W)
   /PCPortReference.PCPortReference.sequential pc_fit.
 change (canonical q <-> safe (to_Zpos p) (to_Zpos d)).
 refine (iff_trans _ (arithmetic _ _ Span D)).
 rewrite -Top -Bottom -(image _ (size_low 39 q)).
 split;first by move=> Eq;exact (f_equal to_Zpos Eq).
 move=> Eq. apply to_Zpos_inj_ss;last exact Eq. by rewrite Wide CommitPCContract.CommitPCContract.pc_sign_extension_width.
Qed.
Theorem observed {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) start xs past:
 RFObservation.logged choices start xs s2 (lane_store u::lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 (canonical (CSRPortPCSequential.CSRPortPCSequential.advance (lane_store u)) <-> bound (lane_store u)).
Proof.
 move=> Log Order Live.
 have Base:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Order).
 rewrite /CSRPortPCResolved.CSRPortPCResolved.head
    (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back v w u Live) in Base.
 have Word:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _
    CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.p76112.
 have Width:size (Store.acc 76112%num (lane_store v))= 39
    by rewrite /lane_store Word fit_uint_low size_low.
 exact (criterion _ _ Width Base).
Qed.
End PCPlusBoundary.
Module PCJumpRange.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCIndirect.CSRPortPCIndirect
 CSRPortPCSumWidth.CSRPortPCSumWidth CSRPortPCResolved.CSRPortPCResolved.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition within a:=(to_Zpos a < 274877906944 \/ 18446743798831644672 <= to_Zpos a)%Z.
Lemma residue (a:Z) : (0 <= a < 18446744073709551616)%Z ->
 (a=PCPlusBoundary.extend39 ((a mod 549755813888)%Z) <->
   (a < 274877906944 \/ 18446743798831644672 <= a)%Z).
Proof.
 move=> Bound.
 have Decomp:=Z.div_mod a 549755813888 ltac:(discriminate).
 have Small:=Z.mod_pos_bound a 549755813888 ltac:(lia).
 rewrite /PCPlusBoundary.extend39.
 case E:(Z.ltb (a mod 549755813888) 274877906944);
   [apply Z.ltb_lt in E|apply Z.ltb_ge in E];lia.
Qed.
Theorem exact_span a:size a= 64 ->(canonical a <-> within a).
Proof.
 move=> W.
 have B:=to_Zpos_bounded a. rewrite W in B.
 have Range:(0<=to_Zpos a<18446744073709551616)%Z by split;[apply to_Zpos_ge0|exact B].
 refine (iff_trans _ (residue _ Range)).
 change (canonical a <-> to_Zpos a=PCPlusBoundary.extend39 ((to_Zpos a mod 2^Z.of_nat 39)%Z)).
 rewrite (to_Zpos_mod_pow2 _ 39) -(PCPlusBoundary.image _ (size_low 39 a)).
 split;first by move=> Eq;exact (f_equal to_Zpos Eq).
 move=> Eq. apply to_Zpos_inj_ss;last exact Eq.
 by rewrite W CommitPCContract.CommitPCContract.pc_sign_extension_width.
Qed.
(* Clearing bit zero of a register jump or the low mode bits of a
   vector does not change whether the address is in the signed range. *)
Lemma block n m p:
 n+m= 64 -> (n= 1 \/ n= 2) ->
 (within (C.fit (Fuint 64) (zeros n++high m (low 64 p))) <-> within (low 64 p)).
Proof.
 move=> Size Kind.
 have Width:size (zeros n++high m (low 64 p))= 64 by rewrite size_cat size_zeros size_high.
 have Val:=@to_Zpos_low_high (low 64 p) n m ltac:(by rewrite size_low).
 have Pos:=@to_Zpos_ge0 (low n (low 64 p)).
 have Top:=to_Zpos_bounded (low n (low 64 p)).
 rewrite size_low in Top.
 rewrite (fit_at_width _ _ Width) /within to_Zpos_cat size_zeros to_Zpos_zeros Val.
 case:Kind=>Eq;subst n.
 - have E:(2^Z.of_nat 1= 2)%Z by reflexivity. rewrite E in Top |- *. lia.
 have E:(2^Z.of_nat 2= 4)%Z by reflexivity. rewrite E in Top |- *. lia.
Qed.
Lemma aligned p:size p= 64 -> (within (align p) <-> within p).
Proof.
 move=> W. have E:=block 1 63 p Logic.eq_refl (or_introl Logic.eq_refl).
 have Exact:low 64 p=p by rewrite -W low_size.
 change (within (align p) <-> within (low 64 p)) in E.
 by rewrite Exact in E.
Qed.
Definition vector z:=within (low 64 (CSRPortPCTrapReference.CSRPortPCTrapReference.reference z)).
Definition ordinary z:=
 (is_zero (Store.acc 19152%num z)=false -> nth false (Store.acc 19460%num z) 1=false) /\ vector z.
Definition forced p z:=
 low 2 p=zeros 2 /\
 high 37 p=low 37 (NBitsDef.extract 63 2 (CSRPortPCTrapReference.CSRPortPCTrapReference.reference z)) /\
 vector z.
Lemma collision p z:forced p z ->
 PCCollision.fits p (CSRPortPCTrapReference.CSRPortPCTrapReference.reference z).
Proof.
 move=> [A [B V]]. split;first exact A. split;first exact B.
 pose q:=CSRPortPCTrapReference.CSRPortPCTrapReference.reference z.
 have W:size (CSRPortPCTrapMath.CSRPortPCTrapMath.stripped q)= 64
   by rewrite /CSRPortPCTrapMath.CSRPortPCTrapMath.stripped fit_uint_low size_low.
 apply (proj2 (exact_span _ W)).
 exact (proj2 (block 2 62 q Logic.eq_refl (or_intror Logic.eq_refl)) V).
Qed.
Lemma trap z:ordinary z -> CSRPortPCTrapMatch.CSRPortPCTrapMatch.limits z.
Proof.
 move=> [Mode V]. split;first exact Mode.
 exact (proj2 (exact_span _ (size_low 64 _)) V).
Qed.

(* The raw inputs are the old architectural pc, the actual rs1 port
   and the immediate.  No reference target bus is part of this test. *)
Definition previous s tail:=
 CSRPortRS1Bank.CSRPortRS1Bank.select (fun i=>RFJoint.before i tail) (Store.acc 26367%num s).
Lemma old_read old (Valid:RFJoint.proved old) choices init start xs final u tail:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::tail) ->
 RFJointCycle.all_before old tail -> Store.acc 30773%num u=previous u tail.
Proof.
 move=> Init Log Earlier.
 have Exec:=RFJointBus.execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
 have Ref:=RFJointReads.read _ Valid _ _ _ _ _ _ _ _ _ Snap Init Hist Log
    (RFJointBus.samples _ _ _ _ _ _ Log) Earlier false.
 rewrite U in Ref. exact Ref.
Qed.
Definition argument s tail k:=match k with
 |Offset=>C.fit (Fuint 64) (LoFirrtl.addB_ext (Store.acc 19147%num s) (Store.acc 52564%num s))
 |Call|Jump=>C.fit (Fuint 64) (previous s tail)
 |Indirect=>C.fit (Fuint 64) (LoFirrtl.addB_ext (C.fit (Fuint 64) (previous s tail)) (Store.acc 52564%num s))
 |_=>zeros 64
 end.
Definition selected s tail:=within (argument s tail (NutFixed.CSRPortPCDestination.CSRPortPCDestination.route s)).
Lemma address {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in forall tail,
 Store.acc 30773%num s=previous s tail ->
 (match NutFixed.CSRPortPCDestination.CSRPortPCDestination.route s with Offset|Call|Jump|Indirect=>True | _=>False end) ->
 (canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected s) <-> selected s tail).
Proof.
 move=> s tail Earlier Valid. rewrite /selected /CSRPortPCJumpSources.CSRPortPCJumpSources.projected.
 unfold s in Earlier,Valid |- *. rewrite (CSRPortPCDestination.CSRPortPCDestination.actual snap).
 have Fit a:C.fit (Fuint 64) (C.fit (Fuint 64) a)=C.fit (Fuint 64) a
   by rewrite !fit_uint_low (low_low _ (leqnn 64)).
 have Span a:(canonical (C.fit (Fuint 64) a) <-> within (C.fit (Fuint 64) a)).
 { apply exact_span. by rewrite fit_uint_low size_low. }
 have Aligned a:canonical (C.fit (Fuint 64) (align (C.fit (Fuint 64) a))) <->
    within (C.fit (Fuint 64) a).
 { refine (iff_trans (Span _) _). have Eq:C.fit (Fuint 64) (align (C.fit (Fuint 64) a))=align (C.fit (Fuint 64) a)
     by rewrite /align Fit.
   rewrite Eq. apply aligned. by rewrite fit_uint_low size_low. }
 case:(CSRPortPCDestination.CSRPortPCDestination.route (C.current_values st)) in Valid |- *;try contradiction;
    rewrite /CSRPortPCDestination.CSRPortPCDestination.value /argument.
 - rewrite Fit. apply Span.
 - rewrite (selected56224 snap) /base Earlier. apply Aligned.
 - rewrite (selected56240 snap) /base Earlier. apply Aligned.
 rewrite (selected65117 snap) /target /base Earlier. apply Aligned.
Qed.
End PCJumpRange.

Module PCReservedEX.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortIFUFlags.CSRPortIFUFlags CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket CSRPortReturnActive.CSRPortReturnActive
 CSRPortEventTrace.CSRPortEventTrace CSRPortCommandTable.CSRPortCommandTable
 CSRPortPCDestination.CSRPortPCDestination PCReservedChoice.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition encoded x:=CSRPortOpcode.CSRPortOpcode.instruction (Store.acc 76035%num x).
Definition selected x z :=
 if is_zero (Store.acc 19315%num z) then
   match CSRPortPCDestination.CSRPortPCDestination.route z with
   | Here=> if CSRPortPCStride.CSRPortPCStride.four x then false else
     (encoded x==bits32 CSRPortCommandTable.CSRPortCommandTable.Call) && (Store.acc 76658%num x==[::false;true])
   | _=>false
   end
 else false.
Lemma other x z: selected x z=false ->
 is_zero (Store.acc 19315%num z)=true -> CSRPortPCDestination.CSRPortPCDestination.route z=Here ->
 CSRPortPCStride.CSRPortPCStride.four x=false -> PCNoReturn.reserved x.
Proof.
 move=> Not Low Here0 Four Code Mode.
 by rewrite /selected Low Here0 Four /encoded Code Mode !eqxx in Not.
Qed.
Definition compatible choices phase z:=
 argument choices phase=plus_four z /\ PCPlusBoundary.bound z.
Lemma nz a:size a= 1 -> ~~ is_zero a=true -> lsb a=true.
Proof. by case:a=>[|[|][|b tail]]. Qed.
Theorem requested {choices phase previous sample states}
 (v:edge_view choices phase previous sample states):
 let x:=lane_store v in
 CSRPortXRetDUT.CSRPortXRetDUT.jump x 0 ->
 is_zero (Store.acc 78459%num x)=false /\
 is_zero (Store.acc 78033%num x)=true /\ is_zero (Store.acc 78131%num x)=true /\
 is_zero (Store.acc 78233%num x)=true.
Proof.
 move=> x [Enable [Func Addr]].
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have V:lsb (Store.acc 76041%num x)=true:=nz _ (unit_width Snap) Enable.
 have Z:lsb (Store.acc 78460%num x)=true.
 { rewrite /x -(e78896 v). unfold x,lane_store in Func.
   unfold lane_store. by rewrite (CSRPortReturnNodes.CSRPortReturnNodes.n78896 Snap) Func. }
 split.
 - unfold x in V,Z |- *. by rewrite (g78459 v) /hit V Z.
 have U:=a78033 Snap. have S0:=a78131 Snap. have M:=a78233 Snap.
 change (active x 78033%num=selects x 2 2) in U.
 change (active x 78131%num=selects x 9 258) in S0.
 change (active x 78233%num=selects x 10 770) in M.
 rewrite /selects Addr in U S0 M.
 have Zero:active x 78033%num=false /\ active x 78131%num=false /\ active x 78233%num=false.
 { rewrite U S0 M. by destruct (ready x). }
 exact (conj (negbFE (proj1 Zero)) (conj (negbFE (proj1 (proj2 Zero)))
    (negbFE (proj2 (proj2 Zero))))).
Qed.
Section Actual.
Context {choices prefix prev i0 s0 i1 s1 i2 s2}
 (v:edge_view choices (F.Cycle (size prefix)) prev i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem permit init start past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start (rcons prefix i0) s0 (x::past) ->
 CSRPortEventRequests.CSRPortEventRequests.checked x z (origin past) ->
 is_zero (Store.acc 11610%num z)=false ->selected x z=true ->
 (CSRPortPCSumWidth.CSRPortPCSumWidth.canonical (CSRPortPCSequential.CSRPortPCSequential.advance z)
   <-> PCPlusBoundary.bound z) ->
 compatible choices (F.Cycle (size prefix)) z ->ticket x z /\ suitable choices (F.Cycle (size prefix)) z.
Proof.
 move=> Init Log [Flags Async] Live. rewrite /selected.
 case Clean:(is_zero (Store.acc 19315%num z));last discriminate.
 case Here0:(CSRPortPCDestination.CSRPortPCDestination.route z);[|by move=> []|by move=> []|by move=> []|by move=> []|by move=> []|by move=> []].
 case Four:(CSRPortPCStride.CSRPortPCStride.four x);first discriminate.
 move=> /andP [/eqP Code _] Span [Choice Range].
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have Low:active z 19315%num=false by rewrite /active Clean.
 have [_ [NoPage _]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet SU Low.
 have [_ [Access [_ [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags (negbT Live).
 have [_ On]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have Valid:active x 75994%num=true by rewrite /active On.
 have [Quiet _]:=Async Valid.
 have Clear:CSRPortEventClear.CSRPortEventClear.pass (origin past).
 { move:Quiet Access Page. case:(origin past)=>[[pkt p]|];last by [].
   move=> Quiet Access Page. split;first by rewrite Quiet.
   exact (conj Access (Logic.eq_trans Page NoPage)). }
 have [Enable Flush]:=CSRPortCommitReady.CSRPortCommitReady.transfer v w u (negbT Live).
 have Command:=CSRPortCommandEX.CSRPortCommandEX.function_code _ _ _ _ _ _ _ CSRPortCommandTable.CSRPortCommandTable.Call
   Init Log Logic.eq_refl Code Clear Enable Flush.
 have [Start Word]:=requested v Command.
 have Seq:is_zero (Store.acc 19530%num z)=false.
 { have E:=PCReferenceMux.selected SU Live Clean. unfold lane_store in Here0. by rewrite Here0 in E. }
 have Ref:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u (negbT Live) NoPage.
 have Wide:is_zero (Store.acc 19533%num z)=false.
 { change (Store.acc 19145%num z=encoded x) in Ref.
   have Bit:=CSRPortPCActualSize.CSRPortPCActualSize.size_bit SU.
   change (is_zero (Store.acc 19533%num z)=(NBitsDef.extract 1 0 (Store.acc 19145%num z)!=[::true;true])) in Bit.
   by rewrite Bit Ref Code. }
 exact (conj (conj Four (conj Clean (conj Seq (conj Wide (conj Start Word))))) (conj Choice (proj2 Span Range))).
Qed.
End Actual.
End PCReservedEX.

From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Import simplssrlib.Var simplssrlib.Store.
Import nbits.NBits.
Import firrtl.Env_with_implicit_widths firrtl.Firrtl_with_implicit_widths firrtl.LoCircuit firrtl.LoFormalExpr firrtl.LoFormalCircuit firrtl.LoFormalExecutionFacts firrtl.LoFormalNodeEquations firrtl.LoFormalSnapshots firrtl.LoFormalVerification firrtl.LoVerification.


Import NutFixed.FixedNutCoreModel.
Import NutProof.LoInputKeys NutProof.LoEvalInputs NutProof.LoExpressionFacts NutProof.LoRunPrefixSamples NutProof.LoRootInstances NutProof.LoRFRegisterFacts NutProof.LoRFInitializationFacts NutProof.TLBRegisterProjection NutProof.X0ConnectionEquations NutProof.ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
Import NutFixed.CheckerSnapshot.
Module PCHalfRegister.
Import ActualFlatEdgeView ActualRegisterLane.
Export SharedCircuitAliases.ExportNodes.
Inductive bank:=Live.
Definition decl (_:bank):=9710.
Definition drive (_:bank):=10024.
Definition reg (_:bank):=86752%num.
Definition clock (_:bank):=81787%num.
Definition width (_:bank):=16.
Definition body (_:bank):=@Eref VarOrder.T 86751%num.
Definition banks:=[::Live].
Lemma listed b : List.In b banks.
Proof. destruct b; cbn [banks List.In];tauto. Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma drivers : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (drive b)) banks =
 map (fun b=>@Sfcnct VarOrder.T (reg b) (body b)) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n b :=
 (decl b < n) && ((drive b < n) && ((reg b \in regs) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (take (decl b) ss) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 (all (register_outside (reg b)) (drop (drive b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending))))).
Lemma checked : all (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma driven b : lo_module_0_stmts = before (drive b) ++
 @Sfcnct VarOrder.T (reg b) (body b)::after (drive b).
Proof.
 have /andP [_ /andP[B _]] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ drivers b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next b :
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (C.value (body b) (lane_store v) (view_types v)).
Proof.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=NutFixed.TLBExecution.ActualRegisterLane.lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 have Free : F.invalid_free (body b)=true by destruct b.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Free) in Ev.
 by rewrite Eq -(Some_inj Ev).
Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
End PCHalfRegister.
From NutFixed Require Import CSRPortIFUIndexWidth FixedCSRTypePath.
Module PCHalfWidth.
Import CSRPortIFUIndexWidth.CSRPortIFUIndexWidth CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma proved:TE.vtyp 86997%num (T.infer S.base ss)=Fuint 32.
Proof. vm_compute;reflexivity. Qed.
Lemma base:86997%num \in T.outputs leaves ss.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma tail_type {choices phase states state te} (snap:S.snapshot choices phase states state te):
 TE.vtyp 86997%num te=Fuint 32.
Proof.
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag:=T.infer_sound te ss leaves S.base Nodes ready Base.
 by rewrite (Ag 86997%num (T.available _ _ base)) proved.
Qed.
End PCHalfWidth.
From NutFixed Require Import ForwardNodes RFPortJointBits CSRPortPCChoice CSRPortPCIBFPorts
 CSRPortPCIBFMode CSRPortPCIBFPulse CSRPortPCIBFCommands CSRPortIFUIndexSource CSRPortIFUBoundaryFacts
 CSRPortIFUBoundaryTypes CSRPortPCIBFStep CSRPortPCIBFPhase CSRPortPCIBFGo.
Module PCHalfWiring.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ForwardNodes.ForwardNodes CSRPortPCChoice.CSRPortPCChoice CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCFIFO.CSRPortPCFIFO ActualFlatEdgeView ActualRegisterLane.
Lemma m86893:check_node dictionary lo_module_0_stmt_9849.
Proof. vm_compute;reflexivity. Qed.
Lemma m86889:check_node dictionary lo_module_0_stmt_9867.
Proof. vm_compute;reflexivity. Qed.
Lemma m86866:check_node dictionary lo_module_0_stmt_9892.
Proof. vm_compute;reflexivity. Qed.
Lemma m86861:check_node dictionary lo_module_0_stmt_9898.
Proof. vm_compute;reflexivity. Qed.
Lemma m86888:check_node dictionary lo_module_0_stmt_9864.
Proof. vm_compute;reflexivity. Qed.
Lemma m86817:check_node dictionary lo_module_0_stmt_9871.
Proof. vm_compute;reflexivity. Qed.
Lemma m86860:check_node dictionary lo_module_0_stmt_9895.
Proof. vm_compute;reflexivity. Qed.
Lemma m86833:check_node dictionary lo_module_0_stmt_9902.
Proof. vm_compute;reflexivity. Qed.
Lemma m86816:check_node dictionary lo_module_0_stmt_9926.
Proof. vm_compute;reflexivity. Qed.
Lemma m86804:check_node dictionary lo_module_0_stmt_9935.
Proof. vm_compute;reflexivity. Qed.
Lemma m86751:check_node dictionary lo_module_0_stmt_9944.
Proof. vm_compute;reflexivity. Qed.
Lemma m87005:check_node dictionary lo_module_0_stmt_9708.
Proof. vm_compute;reflexivity. Qed.
Lemma m87018:check_node dictionary lo_module_0_stmt_9709.
Proof. vm_compute;reflexivity. Qed.
Lemma m87020:check_node dictionary lo_module_0_stmt_9705.
Proof. vm_compute;reflexivity. Qed.
Lemma m87019:check_node dictionary lo_module_0_stmt_9706.
Proof. vm_compute;reflexivity. Qed.
Lemma m86999:check_node dictionary lo_module_0_stmt_9707.
Proof. vm_compute;reflexivity. Qed.
Lemma m86998:check_node dictionary lo_module_0_stmt_9711.
Proof. vm_compute;reflexivity. Qed.
Lemma m87015:check_node dictionary lo_module_0_stmt_9716.
Proof. vm_compute;reflexivity. Qed.
Lemma m87014:check_node dictionary lo_module_0_stmt_9717.
Proof. vm_compute;reflexivity. Qed.
Lemma m87011:check_node dictionary lo_module_0_stmt_9718.
Proof. vm_compute;reflexivity. Qed.
Lemma m87013:check_node dictionary lo_module_0_stmt_9719.
Proof. vm_compute;reflexivity. Qed.
Lemma m87012:check_node dictionary lo_module_0_stmt_9720.
Proof. vm_compute;reflexivity. Qed.
Lemma m87010:check_node dictionary lo_module_0_stmt_9721.
Proof. vm_compute;reflexivity. Qed.
Lemma m87007:check_node dictionary lo_module_0_stmt_9722.
Proof. vm_compute;reflexivity. Qed.
Lemma m87009:check_node dictionary lo_module_0_stmt_9723.
Proof. vm_compute;reflexivity. Qed.
Lemma m87008:check_node dictionary lo_module_0_stmt_9724.
Proof. vm_compute;reflexivity. Qed.
Lemma m87006:check_node dictionary lo_module_0_stmt_9725.
Proof. vm_compute;reflexivity. Qed.
Lemma m87002:check_node dictionary lo_module_0_stmt_9726.
Proof. vm_compute;reflexivity. Qed.
Lemma m87004:check_node dictionary lo_module_0_stmt_9727.
Proof. vm_compute;reflexivity. Qed.
Lemma m87003:check_node dictionary lo_module_0_stmt_9728.
Proof. vm_compute;reflexivity. Qed.
Lemma m87001:check_node dictionary lo_module_0_stmt_9729.
Proof. vm_compute;reflexivity. Qed.
Lemma m87000:check_node dictionary lo_module_0_stmt_9730.
Proof. vm_compute;reflexivity. Qed.
Lemma m86997:check_node dictionary lo_module_0_stmt_9731.
Proof. vm_compute;reflexivity. Qed.
Lemma m86996:check_node dictionary lo_module_0_stmt_9732.
Proof. vm_compute;reflexivity. Qed.
Lemma m86768:check_node dictionary lo_module_0_stmt_9733.
Proof. vm_compute;reflexivity. Qed.
Lemma t81783:check_wire S.table S.base 81783%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma t86752:check_wire S.table S.base 86752%num 16.
Proof. vm_compute;reflexivity. Qed.
Lemma connect:chain S.table S.base regs 64 81783%num 81782%num [::15850].
Proof. vm_compute;reflexivity. Qed.
Definition upper s:=NBitsDef.extract 63 48 (Store.acc 81783%num s).
Definition muxed s:=(pick s 86802%num (pick s 86813%num (pick s 86887%num (Store.acc 86889%num s) (pick s 86892%num (Store.acc 86893%num s) (Store.acc 86752%num s))) (pick s 86831%num (pick s 86859%num (Store.acc 86861%num s) (pick s 86865%num (Store.acc 86866%num s) (Store.acc 86752%num s))) (Store.acc 86752%num s))) (Store.acc 86752%num s)).
Definition save s m:=match m with
 | Idle|Extra=>if jumping s || special s then upper s else Store.acc 86752%num s
 | _=>Store.acc 86752%num s end.
Definition wide a:=low 2 a=[::true;true].
Lemma portion a:size a= 64 ->
 low 16 (NBitsDef.extract 79 48 (a++zeros 16))=NBitsDef.extract 63 48 a.
Proof.
 move=> W.
 have L:low 80 (a++zeros 16)= a++zeros 16.
 { have Z:size (a++zeros 16)= 80 by rewrite size_cat size_zeros W.
   by rewrite -Z low_size. }
 have A:low 64 a= a by rewrite -W low_size.
 have E:low 48 a++high 16 a= a by apply cat_low_high;rewrite W.
 change (low 16 (high 32 (low 80 (a++zeros 16)))=high 16 (low 64 a)).
 rewrite L A -{1}E -catA.
 rewrite (@high_size_cat 32 (low 48 a) (high 16 a ++ zeros 16) ltac:(by rewrite size_cat size_high size_zeros)).
 exact (@low_size_cat 16 _ _ (size_high _ _)).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary LoFormalCircuit.LoFormalCircuit.eval_module.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma driver:C.fit (Fuint 16) (Store.acc 86751%num s)=C.fit (Fuint 16) (muxed s).
Proof.
 have V86752:=input te s 86752%num 16 (wire snap _ _ t86752).
 have V86893:=input te s 86893%num 16 (proj1 (RFJointBits.raw snap 86893%num 81783%num 63 48 m86893)).
 have V86889:=input te s 86889%num 16 (proj1 (RFJointBits.raw snap 86889%num 81783%num 63 48 m86889)).
 have V86866:=input te s 86866%num 16 (proj1 (RFJointBits.raw snap 86866%num 81783%num 63 48 m86866)).
 have V86861:=input te s 86861%num 16 (proj1 (RFJointBits.raw snap 86861%num 81783%num 63 48 m86861)).
 have V86888:=decide snap 86888%num 86892%num _ _ 16 _ _ m86888 V86893 V86752.
 have V86817:=decide snap 86817%num 86887%num _ _ 16 _ _ m86817 V86889 V86888.
 have V86860:=decide snap 86860%num 86865%num _ _ 16 _ _ m86860 V86866 V86752.
 have V86833:=decide snap 86833%num 86859%num _ _ 16 _ _ m86833 V86861 V86860.
 have V86816:=decide snap 86816%num 86831%num _ _ 16 _ _ m86816 V86833 V86752.
 have V86804:=decide snap 86804%num 86813%num _ _ 16 _ _ m86804 V86817 V86816.
 have V86751:=decide snap 86751%num 86802%num _ _ 16 _ _ m86751 V86804 V86752.
 exact (CSRPortPCChoice.CSRPortPCChoice.extract _ _ _ _ _ V86751).
Qed.
Lemma write m:clear s=false ->Store.acc 86762%num s=code m ->
 C.fit (Fuint 16) (Store.acc 86751%num s)=C.fit (Fuint 16) (save s m).
Proof.
 move=> Clean Mode.
 have [A [B _]]:=selectors snap m Mode.
 have [_ [_ [_ [_ [D [E [F0 [G _]]]]]]]]:=CSRPortPCIBFPulse.CSRPortPCIBFPulse.actual snap.
 rewrite driver /muxed /pick (enabled_pc snap Clean) A B D E F0 G.
 rewrite (proj1 (proj2 (RFJointBits.raw snap 86893%num 81783%num 63 48 m86893)))
    (proj1 (proj2 (RFJointBits.raw snap 86889%num 81783%num 63 48 m86889)))
    (proj1 (proj2 (RFJointBits.raw snap 86866%num 81783%num 63 48 m86866)))
    (proj1 (proj2 (RFJointBits.raw snap 86861%num 81783%num 63 48 m86861))).
 by rewrite /save /upper;destruct m;destruct (jumping s),(special s).
Qed.
Lemma cmp n w lit x b k:
 hit n (bin (Bcomp Beq) (num w lit) (ref x)) ->TE.vtyp x te=Fuint k ->
 Store.acc x s=b ->
 TE.vtyp n te=Fuint 1 /\ Store.acc n s=
   C.fit (Fuint 1) (L.ebinop_op (Bcomp Beq) (Fuint w) (Fuint k) (zext (w - size lit) lit) b).
Proof.
 move=> M T Eq. have [Ty0 V]:=read snap _ _ M Logic.eq_refl.
 cbn [L.type_of_fexpr bin ref num] in Ty0.
 split;first exact Ty0. unfold bin,ref,num in V.
 rewrite value_binary value_literal value_ref in V. cbn [L.type_of_fexpr] in V.
 by rewrite T Eq in V.
Qed.
Lemma mask x c y (b:bool) a:
 hit x (gate (ref c) (ref y) blank) ->
 Store.acc c s=[::b] ->RFJointBits.good te s y 32 a ->
 RFJointBits.good te s x 32 (if b then a else zeros 32).
Proof.
 move=> H B [T [E W]]. have [Ty V]:=read snap _ _ H Logic.eq_refl.
 unfold gate,ref,blank,num in V. rewrite value_mux !value_ref value_literal in V.
 cbn [L.type_of_fexpr gate ref blank num] in Ty,V. rewrite T in Ty V.
 rewrite B E in V.
 split;first exact Ty. split.
 - case:b B V=>[_ V|_ V].
   + change (Store.acc x s=C.fit (Fuint 32) (zext 0 a)) in V.
     by rewrite V zext0 (fit_at_width _ _ W).
   exact V.
 by destruct b;[exact W|rewrite size_zeros].
Qed.
Lemma combine x a b bs:
 hit x (bin Bor (ref a) (ref b)) ->
 RFJointBits.good te s a 32 (zeros 32) ->RFJointBits.good te s b 32 bs ->
 RFJointBits.good te s x 32 bs.
Proof.
 move=> H [Ta [Va _]] [Tb [Vb W]].
 have [T V]:=read snap _ _ H Logic.eq_refl.
 unfold bin,ref in V. rewrite value_binary !value_ref in V.
 cbn [L.type_of_fexpr bin ref] in T,V. rewrite Ta Tb in T V.
 rewrite Va Vb in V.
 split;first exact T. split;last exact W.
 change (Store.acc x s=C.fit (Fuint 32) (orB (zext 0 (zeros 32)) (zext 0 bs))) in V.
 have Z:=or0B bs. rewrite W in Z.
 by rewrite V !zext0 Z (fit_at_width _ _ W).
Qed.
Lemma early:Store.acc 86874%num s=[::false;true;true] ->
 RFJointBits.good te s 86997%num 32 (NBitsDef.extract 79 48 (Store.acc 87005%num s)).
Proof.
 move=> A. have T:=CSRPortIFUBoundaryTypes.CSRPortIFUBoundaryTypes.widths snap 86874%num 3 ltac:(vm_compute;reflexivity).
 have W0:Store.acc 87015%num s=[::false]:=proj2 (cmp _ 1 [::false] _ _ _ m87015 T A).
 have W1:Store.acc 87013%num s=[::false]:=proj2 (cmp _ 2 [::false;true] _ _ _ m87013 T A).
 have W2:Store.acc 87009%num s=[::false]:=proj2 (cmp _ 3 [::false;false;true] _ _ _ m87009 T A).
 have W3:Store.acc 87004%num s=[::true]:=proj2 (cmp _ 3 [::false;true;true] _ _ _ m87004 T A).
 have U:=mask _ _ _ false _ m87011 W0 (RFJointBits.raw snap _ _ 31 0 m87014).
 have V:=mask _ _ _ false _ m87010 W1 (RFJointBits.raw snap _ _ 47 16 m87012).
 have R0:=combine _ _ _ _ m87007 U V.
 have D:=mask _ _ _ false _ m87006 W2 (RFJointBits.raw snap _ _ 63 32 m87008).
 have R1:=combine _ _ _ _ m87002 R0 D.
 have E:=mask _ _ _ true _ m87001 W3 (RFJointBits.raw snap _ _ 79 48 m87003).
 have R2:=combine _ _ _ _ m87000 R1 E.
 exact (RFJointBits.alias snap _ _ _ _ m86997 R2).
Qed.
Lemma crossing m:Store.acc 86762%num s=code m ->
 Store.acc 86999%num s=[::~~ CSRPortPCIBFGo.CSRPortPCIBFGo.here m].
Proof.
 move=> M.
 have [A V]:=read snap _ _ m87020 Logic.eq_refl.
 have [B W]:=read snap _ _ m87019 Logic.eq_refl.
 rewrite !value_binary !value_ref !value_literal in V W.
 cbn [L.type_of_fexpr] in V,W. rewrite (wire snap _ _ t86762) M in V W.
 have [_ R]:=read snap _ _ m86999 Logic.eq_refl.
 rewrite value_binary !value_ref in R. cbn [L.type_of_fexpr] in R.
 change (TE.vtyp 87020%num te=Fuint 1) in A.
 change (TE.vtyp 87019%num te=Fuint 1) in B.
 by rewrite R A B V W;destruct m.
Qed.
Lemma joined m:Store.acc 86762%num s=code m ->
 Store.acc 86768%num s=C.fit (Fuint 32)
   (if CSRPortPCIBFGo.CSRPortPCIBFGo.here m then Store.acc 86997%num s
    else Store.acc 86752%num s++Store.acc 87018%num s).
Proof.
 move=> M.
 have [Ty _]:=RFJointBits.raw snap 87018%num 87005%num 15 0 m87018.
 have [A E]:=read snap _ _ m86998 Logic.eq_refl.
 rewrite value_binary !value_ref in E. cbn [L.type_of_fexpr] in A,E.
 rewrite Ty (wire snap _ _ t86752) in A E.
 change (Store.acc 86998%num s=C.fit (Fuint 32) (Store.acc 86752%num s++Store.acc 87018%num s)) in E.
 have R:=decide snap 86996%num 86999%num _ _ 32 _ _ m86996
   (input te s 86998%num 32 A) (input te s 86997%num 32 (PCHalfWidth.tail_type snap)).
 have [T [_ V]]:=R. unfold ref in T,V. rewrite value_ref in V.
 have [_ U]:=read snap _ _ m86768 Logic.eq_refl.
 rewrite value_ref in U.
 cbn [L.type_of_fexpr] in U,T. rewrite T in U.
 by rewrite U V /pick (crossing m M) E;case:(CSRPortPCIBFGo.CSRPortPCIBFGo.here m);rewrite ?fit_idempotent.
Qed.
Lemma saved m:Store.acc 86762%num s=code m ->
 CSRPortPCIBFGo.CSRPortPCIBFGo.here m=true ->
 Store.acc 86874%num s=[::false;true;true] ->wide (Store.acc 86768%num s) ->wide (upper s).
Proof.
 move=> M Here Offset. have W:size (Store.acc 81783%num s)= 64
    by rewrite (path_value snap _ _ _ _ connect) fit_uint_low size_low.
 have [T [X B]]:=RFJointBits.pad snap 87005%num 81783%num 16 64 (Store.acc 81783%num s)
    m87005 (conj (wire snap _ _ t81783) (conj Logic.eq_refl W)).
 have Low:low 16 (Store.acc 86768%num s)=upper s.
 { by rewrite (joined m M) Here fit_uint_low (low_low _ (Logic.eq_refl true:16<=32))
    (proj1 (proj2 (early Offset))) X /upper (portion _ W). }
 rewrite /wide -Low (low_low _ (Logic.eq_refl true:2<=16)). by [].
Qed.
Lemma delivered:Store.acc 86762%num s=code Wait ->
 size (Store.acc 86752%num s)= 16 ->
 wide (Store.acc 86752%num s) ->
 CSRPortIFUIndexSource.CSRPortIFUIndexSource.short s=false.
Proof.
 move=> M W H.
 have Low:low 16 (Store.acc 86768%num s)=Store.acc 86752%num s.
 { rewrite (joined Wait M). change (low 16 (C.fit (Fuint 32)
      (Store.acc 86752%num s++Store.acc 87018%num s))=Store.acc 86752%num s).
   by rewrite fit_uint_low (low_low _ (Logic.eq_refl true:16<=32)) (@low_size_cat 16 _ _ W). }
 rewrite /wide -Low (low_low _ (Logic.eq_refl true:2<=16)) in H.
 by rewrite /CSRPortIFUIndexSource.CSRPortIFUIndexSource.short
   -(@low_as_extract 2 _ (Logic.eq_refl true)) H eqxx.
Qed.
End Edge.
End PCHalfWiring.

From NutFixed Require Import CSRPortPCIBFFlush CSRPortPCClock CSRPortPCIntake CSRPortPCFetchSuffix.
Module PCHalfHistory.
Import ActualFlatEdgeView ActualRegisterLane RFObservation CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFPhase.CSRPortPCIBFPhase
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortIFUIndexSource.CSRPortIFUIndexSource PCHalfWiring.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition valid y:=Store.acc 86762%num y=code Wait ->
 size (Store.acc 86752%num y)= 16 /\ wide (Store.acc 86752%num y).
Lemma idle y:Store.acc 86762%num y=code Idle ->valid y.
Proof. move=> I Wait0. by rewrite I in Wait0. Qed.
Lemma control m x:evolve m x=Wait ->
 m=Wait \/ here m=true /\ special x=true.
Proof.
 destruct m;unfold evolve,here;try unfold ordinary.
 - case:(jumping x);first discriminate. case S0:(special x);first by move=> _;right.
   by case:(more x);case:(finish x).
 - case:(jumping x);first discriminate. case S0:(special x);first by move=> _;right.
   by case:(more x);case:(finish x).
 - by move=> _;left.
 by case:(fire x).
Qed.
Lemma branch (a b c r j t:bool):
 (~~a && b && c && ~~r && ~~j) && t=true ->
 [::a;b;c]=[::false;true;true] /\ r=false.
Proof. by destruct a,b,c,r,j,t;intro H;first [discriminate H|split]. Qed.
Lemma full {choices phase prev i states}
 (v:edge_view choices phase prev i states) m:
 let x:=lane_store v in
 clear x=false ->Store.acc 86762%num x=code m ->here m=true ->special x=true ->
 wide (upper x).
Proof.
 move=> x Clean Mode Here Special.
 have [a [b [c [r [u [w [j [t [Pos [Len [_ [_ [_ [Class _]]]]]]]]]]]]]]:=
   CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v.
 unfold x,special in Special. rewrite Class in Special.
 have [E R0]:=branch _ _ _ _ _ _ Special.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 apply (saved Snap m Mode Here (Logic.eq_trans Pos E)).
 have Q:=proj2 (proj1 (CSRPortIFUIndexSource.CSRPortIFUIndexSource.fields Snap Clean)).
 unfold lane_store in Len. rewrite Q R0 in Len.
 injection Len as Y.
 move:Y. rewrite /short /wide -(@low_as_extract 2 _ (Logic.eq_refl true)).
 by move/negbFE/eqP.
Qed.
Lemma retained_step {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1) m:
 let x:=lane_store v in let y:=lane_store w in
 clear x=false ->Store.acc 86762%num x=code m ->valid x ->
 Store.acc 86762%num y=code (evolve m x) ->valid y.
Proof.
 move=> x y Clean Mode Prior Next Wait0.
 have Eq:evolve m x=Wait.
 { have E:=Logic.eq_trans (Logic.eq_sym Next) Wait0.
   by case:(evolve m x) in E |- *. }
 have Read:Store.acc 86752%num y=C.fit (Fuint 16) (PCHalfWiring.save x m).
 { have Link:=PCHalfRegister.carry w PCHalfRegister.Live _ (view_root v).
   rewrite (PCHalfRegister.next v PCHalfRegister.Live) in Link.
   change (Store.acc 86752%num y=C.fit (Fuint 16)
      (C.value (@Eref VarOrder.T 86751%num) x (view_types v))) in Link.
   rewrite value_ref in Link.
   exact (Logic.eq_trans Link (PCHalfWiring.write (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ Clean Mode)). }
 rewrite Read fit_uint_low. split;first by rewrite size_low.
 rewrite /wide (low_low _ (Logic.eq_refl true:2<=16)).
 have [Old|[Here Cross]]:=control _ _ Eq.
 - subst m. exact (proj2 (Prior Mode)).
 have Good:=full v _ Clean Mode Here Cross.
 have E:PCHalfWiring.save x m=upper x.
 { rewrite /PCHalfWiring.save Cross orbT. by destruct m;try discriminate Here. }
 by rewrite E.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> cold y=false ->valid y.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log Low.
 - have [p [prev [i [v [Tail [Value [Cut Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
   have Old:=proj1 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   have C0:samples inputs=cat p (i::rest) by rewrite Split Cut -cats1 -catA.
   have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run C0 Eval.
   by rewrite Value /cold Reset Old in Low.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 case Cold:(cold (lane_store v)).
 - exact (idle _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_introl Cold))).
 case Clear:(clear (lane_store v)).
 - exact (idle _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_intror Clear))).
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 have Carry:=CSRPortPCIBFStep.CSRPortPCIBFStep.observed v w m Bit Cold Clear Mode.
 exact (retained_step v w _ Clear Mode (IH _ _ _ _ CY Tail Cold) (proj1 Carry)).
Qed.
End Run.
Theorem issued choices inputs result start past n src:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 RFJointPCFetch.walk past=Some (n,src) ->
 forall xs states rest, samples inputs=cat xs rest ->
 logged choices start xs states past -> Store.acc 86762%num src=code Wait ->short src=false.
Proof.
 move=> Run Init. induction past as [|s ss IH];first discriminate.
 cbn [RFJointPCFetch.walk]. rewrite /DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance.
 case E:(is_zero (Store.acc 1343%num s) && is_zero (Store.acc 82722%num s));last discriminate.
 case On:(is_zero (Store.acc 82683%num s)).
 - case:(is_zero (Store.acc 82725%num s));last discriminate.
   move=> At xs states rest Split Log.
   have [p [st [i [v [Tail [Eq [Cut _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
   have Cut0:samples inputs=cat p (i::rest) by rewrite Split Cut -cats1 -catA. exact (IH At _ _ _ Cut0 Tail).
 move=> At xs states rest Split Log.
 have [p [st [i [v [Tail [Eq [Cut Eval]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have Cut0:samples inputs=cat p (i::rest) by rewrite Split Cut -cats1 -catA.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run Cut0 Eval.
 injection At as A B. subst src. subst s.
 have [Low Clean]:=andP E.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 unfold lane_store in Low,Clean,Reset.
 rewrite (CSRPortPCIntake.CSRPortPCIntake.cleared Snap) in Clean.
 rewrite (path_value Snap _ _ _ _ CSRPortPCIntake.CSRPortPCIntake.p1343) in Low.
 move=> Mode.
 have Warm:cold (lane_store v)=false.
 { unfold lane_store,cold. rewrite Reset in Low. rewrite Reset. by move:Low;case:(size p==0). }
 have [W Good]:=retained _ _ _ Run _ _ Init _ _ _ _ Split Log Warm Mode.
 exact (PCHalfWiring.delivered Snap Mode W Good).
Qed.
Definition affected past:=
 exists issue f pkt n src m,
 RFJointPCOrigin.packet past issue f pkt n src /\
 Store.acc 86762%num src=code m /\ m<>Wait /\ PCMarkerSource.risk m src.
Theorem reduce choices inputs result start xs final rest u w x past:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start -> samples inputs=cat xs rest ->
 logged choices start xs final (u::w::x::past) ->
 (~affected past -> ~PCMarkerSource.affected past).
Proof.
 move=> Run Init Split Log Safe [issue [f [pkt [n [src [m [Packet [Mode Risk]]]]]]]].
 apply Safe. exists issue,f,pkt,n,src,m. split;first exact Packet. split;first exact Mode. split;last exact Risk.
 move=> E. subst m.
 have [_ [_ [_ [pre [post [Past At]]]]]]:=Packet.
 have Path:cat (u::w::x::rcons post pkt) pre=u::w::x::past.
 { change (u::w::x::(rcons post pkt++pre)=u::w::x::past). by rewrite -cats1 -catA Past. }
 rewrite -Path in Log.
 have [p [st [tail [Cut Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix
    choices inputs start pre (u::w::x::rcons post pkt) xs final rest Split Log.
 have Long:=issued _ _ _ _ _ _ _ Run Init At _ _ _ Cut Old Mode.
 have Short:short src=true:=proj1 Risk. by rewrite Long in Short.
Qed.
End PCHalfHistory.

From NutFixed Require Import CSRPortGuardEdges CSRPortTrapEdges CSRPortTrapSources CSRPortGuardSources CSRPortTrapPC CSRPortDecode CSRPortALU CSRPortData CSRPortPCChoice CSRTypePath CSRRegister CSRPortPCProtocol CSRPortConfigEdges CSRPortConfig CSRPortPCWarm FixedCSRAliases.
Module PCSystemCell.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Definition body (src:VarOrder.T):=@Emux VarOrder.T (@Eref VarOrder.T 76042%num)
 (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T src).
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Section Cell.
Variables (reg src:VarOrder.T) (decl drive:nat).
Hypothesis binding:CSRRegister.CSRRegister.binding lo_module_0_stmts reg 64 76043%num decl drive (body src).
Hypothesis pending_frame:all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets reg) nut_pending.
Lemma declaration_split : lo_module_0_stmts = take decl lo_module_0_stmts ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register reg 64 76043%num) :: drop decl.+1 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split : lo_module_0_stmts = take drive lo_module_0_stmts ++
 @Sfcnct VarOrder.T reg (body src) :: drop drive.+1 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Theorem next_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 TE.vtyp src (view_types view) = Fuint 64 ->
 Store.acc reg (C.next_registers (view_state view)) =
 if is_zero (Store.acc 76042%num (lane_store view))
 then C.fit (Fuint 64) (Store.acc src (lane_store view)) else zeros 64.
Proof.
 move=> Typ.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding.
 have [word [Value Saved]] := NutFixed.TLBExecution.ActualRegisterLane.lane_driver_value view reg 64 76043%num
 (take decl lo_module_0_stmts) (drop decl.+1 lo_module_0_stmts)
 (take drive lo_module_0_stmts) (drop drive.+1 lo_module_0_stmts)
 (body src) declaration_split drive_split Member Before After Tail.
 rewrite (F.invalid_free_value (body src) choices phase [::] _ (lane_store view) (view_types view) Logic.eq_refl) in Value.
 unfold body in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 case Reset:(is_zero (Store.acc 76042%num (lane_store view))) in Value |- *;
 injection Value as Eq; rewrite Saved -Eq.
 - change (C.fit (Fuint 64) (zext 0 (Store.acc src (lane_store view)))=
    C.fit (Fuint 64) (Store.acc src (lane_store view))). by rewrite zext0.
 reflexivity.
Qed.
Theorem current_carry {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous = Some old ->
 Store.acc reg (lane_store view) = Store.acc reg (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (lane_current_carry view reg 64 76043%num
 (take decl lo_module_0_stmts) (drop decl.+1 lo_module_0_stmts)
 old Root declaration_split After pending_frame).
Qed.
Theorem initialized choices sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc reg (C.current_values st) = zeros 64 /\
 Store.acc reg (C.next_registers st) = zeros 64.
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 reg 64 76043%num (take decl lo_module_0_stmts) (drop decl.+1 lo_module_0_stmts)
 nutcore_top_lookup declaration_split After pending_frame Init).
Qed.

End Cell.
End PCSystemCell.

Module PCEpcTrap.
Lemma widths_for te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortTrapWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortTrapWriteCertificate.leaves te CSRPortTrapWriteCertificate.initial ->
 forall i w,List.In (i,w) CSRPortTrapWriteCertificate.required -> TE.vtyp i te=Fuint w.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortTrapWriteCertificate.type_slice CSRPortTrapWriteCertificate.leaves CSRPortTrapWriteCertificate.initial Nodes CSRPortTrapWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortTrapWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 exact Width.
Qed.
Import CSRPortTrapWriteCertificate ActualFlatEdgeView CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Local Opaque leaves.
Lemma width {choices phase previous sample states} (v:edge_view choices phase previous sample states) i:
 (i,64) \in required -> TE.vtyp i (view_types v)=Fuint 64.
Proof.
 move=> H. have M:List.In (i,64) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right;exact (IH H)]. }
 refine (widths_for _ _ _ i 64 M).
 - move=> x e Incl. have H0:List.In (@Snode VarOrder.T x e) statements by apply List.in_or_app;left.
   exact (proj1 (view_nodes v _ _ (CSRPortTrapWriteEvaluation.member _ H0))).
 move=> x Inx. have /andP[Types _]:=frame_checked.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types Inx.
 have Frame: TE.find x (view_types v)=TE.find x initial.
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;[exact (view_settle v)|exact Outside]. }
 exact (CSRPortTrapWriteEvaluation.type_congruence x _ _ Frame).
Qed.
Lemma frame:all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76571%num) nut_pending.
Proof.
 have H:List.In 76571%num CSRPortTrapWriteCertificate.regs by left.
 have /andP[_ Frames]:=frame_checked.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Frames H).
Qed.
Definition next_value:=@PCSystemCell.next_value 76571%num 76668%num 19653 22845 CSRPortTrapBindings.sepc_dut_binding.
Arguments next_value {choices phase previous sample states} _ _.
Definition current_carry:=@PCSystemCell.current_carry 76571%num 76668%num 19653 22845 CSRPortTrapBindings.sepc_dut_binding frame.
Arguments current_carry {choices phase previous sample states} _ _ _.
Definition initialized:=@PCSystemCell.initialized 76571%num 76668%num 19653 22845 CSRPortTrapBindings.sepc_dut_binding frame.
Lemma n20032:check_node dictionary lo_module_0_stmt_20032. Proof. vm_compute;reflexivity. Qed.
Lemma n21401:check_node dictionary lo_module_0_stmt_21401. Proof. vm_compute;reflexivity. Qed.
Lemma n21489:check_node dictionary lo_module_0_stmt_21489. Proof. vm_compute;reflexivity. Qed.
Lemma w76571:(76571%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
Lemma w79193:(79193%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
Lemma w78021:(78021%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
End PCEpcTrap.

Module PCEpcGuard.
Lemma widths_for te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortGuardWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortGuardWriteCertificate.leaves te CSRPortGuardWriteCertificate.initial ->
 forall i w,List.In (i,w) CSRPortGuardWriteCertificate.required -> TE.vtyp i te=Fuint w.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortGuardWriteCertificate.type_slice CSRPortGuardWriteCertificate.leaves CSRPortGuardWriteCertificate.initial Nodes CSRPortGuardWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortGuardWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortGuardWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortGuardWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 exact Width.
Qed.
Import CSRPortGuardWriteCertificate ActualFlatEdgeView CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Local Opaque leaves.
Lemma width {choices phase previous sample states} (v:edge_view choices phase previous sample states) i:
 (i,64) \in required -> TE.vtyp i (view_types v)=Fuint 64.
Proof.
 move=> H. have M:List.In (i,64) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right;exact (IH H)]. }
 refine (widths_for _ _ _ i 64 M).
 - move=> x e Incl. have H0:List.In (@Snode VarOrder.T x e) statements by apply List.in_or_app;left.
   exact (proj1 (view_nodes v _ _ (CSRPortGuardWriteEvaluation.member _ H0))).
 move=> x Inx. have /andP[Types _]:=frame_checked.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types Inx.
 have Frame: TE.find x (view_types v)=TE.find x initial.
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;[exact (view_settle v)|exact Outside]. }
 exact (CSRPortGuardWriteEvaluation.type_congruence x _ _ Frame).
Qed.
Lemma frame:all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76583%num) nut_pending.
Proof.
 have H:List.In 76583%num CSRPortGuardWriteCertificate.regs by left.
 have /andP[_ Frames]:=frame_checked.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Frames H).
Qed.
Definition next_value:=@PCSystemCell.next_value 76583%num 76688%num 19519 22823 CSRPortGuardBindings.mepc_dut_binding.
Arguments next_value {choices phase previous sample states} _ _.
Definition current_carry:=@PCSystemCell.current_carry 76583%num 76688%num 19519 22823 CSRPortGuardBindings.mepc_dut_binding frame.
Arguments current_carry {choices phase previous sample states} _ _ _.
Definition initialized:=@PCSystemCell.initialized 76583%num 76688%num 19519 22823 CSRPortGuardBindings.mepc_dut_binding frame.
Lemma n20232:check_node dictionary lo_module_0_stmt_20232. Proof. vm_compute;reflexivity. Qed.
Lemma n21413:check_node dictionary lo_module_0_stmt_21413. Proof. vm_compute;reflexivity. Qed.
Lemma n21493:check_node dictionary lo_module_0_stmt_21493. Proof. vm_compute;reflexivity. Qed.
Lemma w76583:(76583%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
Lemma w79041:(79041%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
Lemma w78009:(78009%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
Lemma vec_frame:all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76595%num) nut_pending.
Proof.
 have H:List.In 76595%num CSRPortGuardWriteCertificate.regs by do 2 right;left.
 have /andP[_ Frames]:=frame_checked.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Frames H).
Qed.
Definition vec_next_value:=@PCSystemCell.next_value 76595%num 76692%num 19515 22819 CSRPortGuardBindings.mtvec_dut_binding.
Arguments vec_next_value {choices phase previous sample states} _ _.
Definition vec_current_carry:=@PCSystemCell.current_carry 76595%num 76692%num 19515 22819 CSRPortGuardBindings.mtvec_dut_binding vec_frame.
Arguments vec_current_carry {choices phase previous sample states} _ _ _.
Definition vec_initialized:=@PCSystemCell.initialized 76595%num 76692%num 19515 22819 CSRPortGuardBindings.mtvec_dut_binding vec_frame.
Lemma n20097:check_node dictionary lo_module_0_stmt_20097. Proof. vm_compute;reflexivity. Qed.
Lemma w76595:(76595%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
Lemma w79153:(79153%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
End PCEpcGuard.

Module PCEpcConfig.
Lemma widths_for te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortConfigWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortConfigWriteCertificate.leaves te CSRPortConfigWriteCertificate.initial ->
 forall i w,List.In (i,w) CSRPortConfigWriteCertificate.required -> TE.vtyp i te=Fuint w.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortConfigWriteCertificate.type_slice CSRPortConfigWriteCertificate.leaves CSRPortConfigWriteCertificate.initial Nodes CSRPortConfigWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortConfigWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 exact Width.
Qed.
Import CSRPortConfigWriteCertificate ActualFlatEdgeView CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Local Opaque leaves.
Lemma width {choices phase previous sample states} (v:edge_view choices phase previous sample states) i:
 (i,64) \in required -> TE.vtyp i (view_types v)=Fuint 64.
Proof.
 move=> H. have M:List.In (i,64) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right;exact (IH H)]. }
 refine (widths_for _ _ _ i 64 M).
 - move=> x e Incl. have H0:List.In (@Snode VarOrder.T x e) statements by apply List.in_or_app;left.
   exact (proj1 (view_nodes v _ _ (CSRPortConfigWriteEvaluation.member _ H0))).
 move=> x Inx. have /andP[Types _]:=frame_checked.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types Inx.
 have Frame: TE.find x (view_types v)=TE.find x initial.
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;[exact (view_settle v)|exact Outside]. }
 exact (CSRPortConfigWriteEvaluation.type_congruence x _ _ Frame).
Qed.
Lemma vec_frame:all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76573%num) nut_pending.
Proof.
 have H:List.In 76573%num CSRPortConfigWriteCertificate.regs by do 4 right;left.
 have /andP[_ Frames]:=frame_checked.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Frames H).
Qed.
Definition vec_next_value:=@PCSystemCell.next_value 76573%num 76670%num 19651 22843 CSRPortConfigBindings.stvec_dut_binding.
Arguments vec_next_value {choices phase previous sample states} _ _.
Definition vec_current_carry:=@PCSystemCell.current_carry 76573%num 76670%num 19651 22843 CSRPortConfigBindings.stvec_dut_binding vec_frame.
Arguments vec_current_carry {choices phase previous sample states} _ _ _.
Definition vec_initialized:=@PCSystemCell.initialized 76573%num 76670%num 19651 22843 CSRPortConfigBindings.stvec_dut_binding vec_frame.
Lemma n20025:check_node dictionary lo_module_0_stmt_20025. Proof. vm_compute;reflexivity. Qed.
Lemma w76573:(76573%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
Lemma w79200:(79200%num,64) \in required. Proof. vm_compute;reflexivity. Qed.
End PCEpcConfig.

Module PCEpcHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCChoice.CSRPortPCChoice
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCEpcTarget.CSRPortPCEpcTarget
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode PCJumpRange.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition reg (b:bool):=if b then 76571%num else 76583%num.
Definition lane (b:bool):=if b then 79194%num else 79042%num.
Definition payload (b:bool):=if b then 79193%num else 79041%num.
Definition captured (b:bool):=if b then 78021%num else 78009%num.
Definition trap (b:bool) s:=active s 77895%num && (active s 77999%num == b).
Definition write (b:bool) s:=
 let width:=if b then 9 else 10 in
 let address:=if b then 321 else 833 in
 ~~is_zero (NutFixed.CSRPortDecode.CSRPortDecode.run_binop Band 1 1 (Store.acc 79019%num s)
 (NutFixed.CSRPortDecode.CSRPortDecode.run_binop (Bcomp Beq) 12 width (Store.acc 78898%num s)
   (CSRPortDecode.CSRPortDecode.literal width (from_nat width address)))).
Definition candidate s:=CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.ex_request s).
Fixpoint safe b (past:seq Store.t):Prop:=
 if past is s::older then
  if active s 76042%num || trap b s then True else
  if write b s then within (candidate s) else safe b older
 else True.
Definition drive b s:=
 if active s 76042%num then zeros 64 else norm
  (if trap b s then Store.acc (captured b) s else
   if active s (lane b) then Store.acc (payload b) s else epc s b).
Lemma zero:within (zeros 64).
Proof. left. change (0<274877906944)%Z. lia. Qed.
Lemma norm64 a:low 64 (norm a)=norm a.
Proof. rewrite -fit_uint_low. exact (twice _). Qed.
Lemma data64 s:norm (candidate s)=candidate s.
Proof. unfold candidate. destruct (CSRPortALU.CSRPortALU.ex_request s). exact (twice _). Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation s:=(lane_store v).
Local Notation te:=(view_types v).
Let snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
Lemma carry b prior:C.state_at [::] previous=Some prior ->
 epc s b=Store.acc (reg b) (C.next_registers prior).
Proof. case:b; [exact (PCEpcTrap.current_carry v prior)|exact (PCEpcGuard.current_carry v prior)]. Qed.
Lemma next b:Store.acc (reg b) (C.next_registers (view_state v))=drive b s.
Proof.
 case:b.
 - have Old:=input te s _ _ (PCEpcTrap.width v _ PCEpcTrap.w76571).
   have D:=input te s _ _ (PCEpcTrap.width v _ PCEpcTrap.w79193).
   have T:=input te s _ _ (PCEpcTrap.width v _ PCEpcTrap.w78021).
   have A:=decide snap 77906%num 79194%num _ _ 64 _ _ PCEpcTrap.n20032 D Old.
   have B:=decide snap 77907%num 77999%num _ _ 64 _ _ PCEpcTrap.n21401 T A.
   have P:=decide snap 76668%num 77895%num _ _ 64 _ _ PCEpcTrap.n21489 B A.
   have Q:=CSRPortPCChoice.CSRPortPCChoice.extract te s 76668%num 64 _ P.
   rewrite /reg (PCEpcTrap.next_value v (proj1 P)) Q /drive /trap /active /pick. cbn [lane payload captured epc].
   by case:(is_zero (Store.acc 76042%num s));case:(is_zero (Store.acc 77895%num s));
      case:(is_zero (Store.acc 77999%num s));case:(is_zero (Store.acc 79194%num s)).
 have Old:=input te s _ _ (PCEpcGuard.width v _ PCEpcGuard.w76583).
 have D:=input te s _ _ (PCEpcGuard.width v _ PCEpcGuard.w79041).
 have T:=input te s _ _ (PCEpcGuard.width v _ PCEpcGuard.w78009).
 have A:=decide snap 77898%num 79042%num _ _ 64 _ _ PCEpcGuard.n20232 D Old.
 have B:=decide snap 77899%num 77999%num _ _ 64 _ _ PCEpcGuard.n21413 A T.
 have P:=decide snap 76688%num 77895%num _ _ 64 _ _ PCEpcGuard.n21493 B A.
 have Q:=CSRPortPCChoice.CSRPortPCChoice.extract te s 76688%num 64 _ P.
 rewrite /reg (PCEpcGuard.next_value v (proj1 P)) Q /drive /trap /active /pick. cbn [lane payload captured epc].
 by case:(is_zero (Store.acc 76042%num s));case:(is_zero (Store.acc 77895%num s));
    case:(is_zero (Store.acc 77999%num s));case:(is_zero (Store.acc 79042%num s)).
Qed.
Variable Eval:LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false=Some states.
Lemma source b:active s (lane b)=write b s /\ Store.acc (payload b) s=candidate s /\
 Store.acc (captured b) s=run_binop Bcat 25 39
   (Store.acc (if b then 78026%num else 78023%num) s) (Store.acc 76034%num s).
Proof.
 case:b.
 - have F0:=CSRPortTrapLocal.evaluation _ _ _ _ _ _ Eval.
   rewrite /CSRPortTrapLocal.good (view_root v) in F0.
   have [Op [Effects _]]:=F0.
   have [_ [_ [_ [_ [_ [_ [D [_ [_ [_ [_ [_ [_ [G T]]]]]]]]]]]]]]:=Effects.
   split;first exact (f_equal (fun word=>~~is_zero word) G).
   exact (conj (eq_trans D (proj1 Op)) T).
 have F0:=CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortGuardLocal.good (view_root v) in F0.
 have [Op [Effects _]]:=F0.
 have [_ [_ [_ [_ [_ [_ [D [_ [_ [_ [_ [_ [_ [G [T _]]]]]]]]]]]]]]]:=Effects.
 split;first exact (f_equal (fun word=>~~is_zero word) G).
 exact (conj (eq_trans D (proj1 Op)) T).
Qed.
Lemma capture b:trap b s->within (norm (Store.acc (captured b) s)).
Proof.
 move/andP=> [_ /eqP Select].
 have H:=CSRPortTrapPC.CSRPortTrapPC.high snap.
 rewrite Select in H.
 have W:size (Store.acc 76112%num s)=39.
 { by rewrite (path_value snap _ _ _ _ CSRPortTrapPC.CSRPortTrapPC.execute) fit_uint_low size_low. }
 rewrite (proj2 (proj2 (source b))) -H.
 change (within (C.fit (Fuint 64) (pc (Store.acc 76112%num s)))).
 rewrite pc_fit. apply (proj1 (exact_span _ (CommitPCContract.CommitPCContract.pc_sign_extension_width _))).
 by rewrite /CSRPortPCSumWidth.CSRPortPCSumWidth.canonical
    (CSRPortPCSumWidth.CSRPortPCSumWidth.keep _ W).
Qed.
Lemma update_choice (flag:bool) (P:Prop) data old:
 norm data=data -> (P <-> within (low 64 old)) ->
 ((if flag then within data else P) <->within (norm (if flag then data else old))).
Proof.
 move=> D Prev. destruct flag.
 - rewrite D. exact (iff_refl _).
 rewrite /norm fit_uint_low. exact Prev.
Qed.
Lemma update b past:(safe b past <-> within (low 64 (epc s b))) ->
 (safe b (s::past) <-> within (low 64 (Store.acc (reg b) (C.next_registers (view_state v))))).
Proof.
 move=> Prior. rewrite next /drive. cbn [safe].
 case Reset:(active s 76042%num).
 - change (True <-> within (low 64 (zeros 64))).
   have E:low 64 (zeros 64)=zeros 64 by rewrite -{1}(size_zeros 64) low_size.
   rewrite E. exact (conj (fun _=>zero) (fun _=>Logic.I)).
 rewrite norm64. case Hit:(trap b s).
 - exact (conj (fun _=>capture b Hit) (fun _=>Logic.I)).
 have [Grant [Data _]]:=source b.
 rewrite Grant Data. exact (update_choice (write b s) (safe b past) (candidate s) (epc s b) (data64 s) Prior).
Qed.
End Edge.
Lemma initial choices inputs start b:ProtocolRun.initial_run choices inputs start ->
 exists st,C.state_at [::] start=Some st /\ Store.acc (reg b) (C.next_registers st)=zeros 64.
Proof.
 move=> Init. case:b.
 - have [st [Root [_ E]]]:=PCEpcTrap.initialized choices _ _ Init. exists st. exact (conj Root E).
 have [st [Root [_ E]]]:=PCEpcGuard.initialized choices _ _ Init. exists st. exact (conj Root E).
Qed.
Theorem stored choices inputs start xs final past:ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final past ->
 forall b,exists st,C.state_at [::] final=Some st /\
  (safe b past<->within (low 64 (Store.acc (reg b) (C.next_registers st)))).
Proof.
 move=> Init Log. induction Log as [|prefix previous stores sample states st Old IH Eval Root];move=> b.
 - have [st [Root E]]:=initial _ _ _ b Init. exists st. split;first exact Root.
   have L:low 64 (zeros 64)=zeros 64 by rewrite -{1}(size_zeros 64) low_size.
   rewrite E L. exact (conj (fun _=>zero) (fun _=>Logic.I)).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Id:=Some_inj Root. subst st.
 have [prior [Prev Good]]:=IH b.
 exists (view_state v). split;first exact (view_root v).
 apply (update v Eval b stores). by rewrite (carry v b prior Prev).
Qed.
Theorem surviving choices inputs start prefix previous past sample states
 (v:edge_view choices (F.Cycle (size prefix)) previous sample states):
 ProtocolRun.initial_run choices inputs start ->RFObservation.logged choices start prefix previous past ->
 forall b,safe b past <->within (low 64 (epc (lane_store v) b)).
Proof.
 move=> Init Pre b. have [prior [Prev Good]]:=stored _ _ _ _ _ _ Init Pre b.
 by rewrite (carry v b prior Prev).
Qed.
End PCEpcHistory.

Module PCVectorHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCChoice.CSRPortPCChoice
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortPCTrapReference.CSRPortPCTrapReference.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition reg (b:bool):=if b then 76573%num else 76595%num.
Definition write (b:bool) s:=
 let width:=if b then 9 else 10 in
 let address:=if b then 261 else 773 in
 ~~is_zero (NutFixed.CSRPortDecode.CSRPortDecode.run_binop Band 1 1 (Store.acc 79019%num s)
    (NutFixed.CSRPortDecode.CSRPortDecode.run_binop (Bcomp Beq) 12 width (Store.acc 78898%num s)
    (CSRPortDecode.CSRPortDecode.literal width (from_nat width address)))).
Fixpoint last_write b (past:seq Store.t):bits:=
 if past is s::older then
  if active s 76042%num then zeros 64 else
  if write b s then PCEpcHistory.candidate s else last_write b older
 else zeros 64.
Definition target z past:=last_write (~~is_zero (Store.acc 19152%num z)) past.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation s:=(lane_store v).
Local Notation te:=(view_types v).
Let snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
Lemma carry b prior:C.state_at [::] previous=Some prior ->
 Store.acc (reg b) s=Store.acc (reg b) (C.next_registers prior).
Proof. case:b; [exact (PCEpcConfig.vec_current_carry v prior)|exact (PCEpcGuard.vec_current_carry v prior)]. Qed.
Lemma next b:
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false=Some states ->
 Store.acc (reg b) (C.next_registers (view_state v))=
 if active s 76042%num then zeros 64 else
 if write b s then PCEpcHistory.candidate s else norm (Store.acc (reg b) s).
Proof.
 move=> Eval. case:b.
 - have Old:=input te s _ _ (PCEpcConfig.width v _ PCEpcConfig.w76573).
   have D:=input te s _ _ (PCEpcConfig.width v _ PCEpcConfig.w79200).
   have P:=decide snap 76670%num 79201%num _ _ 64 _ _ PCEpcConfig.n20025 D Old.
   have Q:=CSRPortPCChoice.CSRPortPCChoice.extract te s 76670%num 64 _ P.
   have H:=CSRPortConfigLocal.evaluation _ _ _ _ _ _ Eval.
   rewrite /CSRPortConfigLocal.good (view_root v) in H.
   have [Op [_ [_ [Effects _]]]]:=H.
   have [_ [_ [_ [_ [_ [_ [Data [_ [_ [_ [_ [_ [_ Grant]]]]]]]]]]]]]:=Effects.
   have G:active s 79201%num=write true s:=f_equal (fun a=>~~is_zero a) Grant.
   have A:Store.acc 79200%num s=PCEpcHistory.candidate s:=eq_trans Data (proj1 Op).
   cbn [reg]. rewrite (PCEpcConfig.vec_next_value v (proj1 P)) Q /pick -G A /active.
   case:(is_zero (Store.acc 76042%num s));last reflexivity.
   case:(is_zero (Store.acc 79201%num s));first reflexivity.
   exact (PCEpcHistory.data64 _).
 have Old:=input te s _ _ (PCEpcGuard.width v _ PCEpcGuard.w76595).
 have D:=input te s _ _ (PCEpcGuard.width v _ PCEpcGuard.w79153).
 have P:=decide snap 76692%num 79154%num _ _ 64 _ _ PCEpcGuard.n20097 D Old.
 have Q:=CSRPortPCChoice.CSRPortPCChoice.extract te s 76692%num 64 _ P.
 have H:=CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortGuardLocal.good (view_root v) in H.
 have [Op [_ [Effects _]]]:=H.
 have [_ [_ [_ [_ [_ [_ [Data [_ [_ [_ [_ [_ [_ [Grant _]]]]]]]]]]]]]]:=Effects.
 have G:active s 79154%num=write false s:=f_equal (fun a=>~~is_zero a) Grant.
 have A:Store.acc 79153%num s=PCEpcHistory.candidate s:=eq_trans Data (proj1 Op).
 cbn [reg]. rewrite (PCEpcGuard.vec_next_value v (proj1 P)) Q /pick -G A /active.
 case:(is_zero (Store.acc 76042%num s));last reflexivity.
 case:(is_zero (Store.acc 79154%num s));first reflexivity.
 exact (PCEpcHistory.data64 _).
Qed.
End Edge.
Lemma stable b past:norm (last_write b past)=last_write b past.
Proof.
 elim:past=> [|s past IH];first reflexivity.
 cbn [last_write]. case:(active s 76042%num);first reflexivity.
 case:(write b s);first exact (PCEpcHistory.data64 _). exact IH.
Qed.
Lemma initial choices inputs start b:ProtocolRun.initial_run choices inputs start ->
 exists st,C.state_at [::] start=Some st /\ Store.acc (reg b) (C.next_registers st)=zeros 64.
Proof.
 move=> Init. case:b.
 - have [st [Root [_ E]]]:=PCEpcConfig.vec_initialized choices _ _ Init. exists st. exact (conj Root E).
 have [st [Root [_ E]]]:=PCEpcGuard.vec_initialized choices _ _ Init. exists st. exact (conj Root E).
Qed.
Theorem stored choices inputs start xs final past:ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final past ->
 forall b,exists st,C.state_at [::] final=Some st /\
  Store.acc (reg b) (C.next_registers st)=last_write b past.
Proof.
 move=> Init Log. induction Log as [|prefix previous stores sample states st Old IH Eval Root];move=> b.
 - exact (initial _ _ _ b Init).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Id:=Some_inj Root. subst st.
 have [prior [Prev Good]]:=IH b.
 exists (view_state v). split;first exact (view_root v).
 by rewrite (next v b Eval) (carry v b prior Prev) Good stable.
Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem address inputs start prefix past:
 ProtocolRun.initial_run choices inputs start -> RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 active z 11610%num=true ->
 CSRPortAnchors.CSRPortAnchors.prior p1 s0 s1 ->
 CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RMtvec p1 (Some s0) s1 ->
 reference z=target z past.
Proof.
 move=> Init Log Eval Live Plain State.
 have Anch b:norm (Store.acc (reg b) x)=last_write b past.
 { have [prior [Prev Val]]:=stored _ _ _ _ _ _ Init Log b.
   by rewrite (carry v b prior Prev) Val stable. }
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 rewrite /reference /target. case:(is_zero (Store.acc 19152%num z)).
 - have M:Store.acc 19340%num z=low 64 (Store.acc 11513%num z):=
    FixedCSRAliases.FixedCSRAliases.current Snap _ CSRPortPCTrapStored.CSRPortPCTrapStored.m.
   have Eq:=CSRPortStored.CSRPortStored.linked v w u CSRPortPhysical.CSRPortPhysical.RMtvec
     State (CSRPortPCWarm.CSRPortPCWarm.warm v w u Live) Eval.
   rewrite M -fit_uint_low. exact (eq_trans Eq (Anch false)).
 have S0:Store.acc 19460%num z=low 64 (Store.acc 11085%num z):=
   FixedCSRAliases.FixedCSRAliases.current Snap _ CSRPortPCTrapStored.CSRPortPCTrapStored.supervisor.
 have Eq:=CSRPortAnchors.CSRPortAnchors.linked v w u Plain Eval CSRPortPlainRead.CSRPortPlainRead.STVec.
 rewrite S0 -fit_uint_low. exact (eq_trans Eq (Anch true)).
Qed.
End Triple.
Definition ordinary z past:=
 (is_zero (Store.acc 19152%num z)=false -> nth false (target z past) 1=false) /\
 PCJumpRange.within (target z past).
Definition forced p z past:=
 low 2 p=zeros 2 /\ high 37 p=low 37 (NBitsDef.extract 63 2 (target z past)) /\
 PCJumpRange.within (target z past).
Lemma lower z past:reference z=target z past ->
 PCJumpRange.vector z<->PCJumpRange.within (target z past).
Proof. move=> Eq. rewrite /PCJumpRange.vector Eq -fit_uint_low. change (PCJumpRange.within (norm (target z past)) <-> PCJumpRange.within (target z past)). by rewrite /target stable. Qed.
Lemma compatible z past:reference z=target z past ->
 (ordinary z past <->PCJumpRange.ordinary z).
Proof.
 move=> Eq. have [A B]:=lower _ _ Eq.
 split;move=> [H V].
 - split;last exact (B V). move=> F. specialize (H F). by rewrite -Eq /reference F in H.
 split;last exact (A V). move=> F. by rewrite -Eq /reference F;apply H.
Qed.
Lemma conflict p z past:reference z=target z past ->
 (forced p z past <->PCJumpRange.forced p z).
Proof. move=> Eq. have [A B]:=lower _ _ Eq.
 split;move=> [H [K V]].
 - refine (conj H (conj _ (B V))). by rewrite Eq.
 refine (conj H (conj _ (A V))). by rewrite Eq in K. Qed.
End PCVectorHistory.

From NutFixed Require Import CSRPortPCOffsetPair CSRPortPCBitsDirect CSRPortPCCompactBits
 CSRPortPCBitsCompactDut CSRPortPCPattern CSRPortPCSlot CSRPortPCPatternKind CSRPortPCBitsControl CSRPortPCUniqueImmediate
 CSRPortPCIndirectSlot CSRPortPCIndirectHit CSRPortPCIndirectValue CSRPortPCIndirectRS CSRPortPCWordValid
 RFPortJointImmValue CSRPortPCDestination CSRPortCommandCommit CSRPortPCActualSize.
Module PCInputClass.
Import CSRRead CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCPattern.CSRPortPCPattern
 CSRPortPCBitsDirect.CSRPortPCBitsDirect CSRPortPCBitsCompactDut.CSRPortPCBitsCompactDut.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition decode word:=
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BEQ word then Some BEQ else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BNE word then Some BNE else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BLT word then Some BLT else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BGE word then Some BGE else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BLTU word then Some BLTU else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BGEU word then Some BGEU else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit JAL word then Some JAL else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BEQZ word then Some BEQZ else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit BNEZ word then Some BNEZ else
 if CSRPortPCWordValid.CSRPortPCWordValid.lit CJ word then Some CJ else
 None.

Definition offset f b:=match f with
 |BEQZ|BNEZ=>term85525 Store.empty b
 |CJ=>term85527 Store.empty b
 |JAL=>term85669 Store.empty b
 |_=>term85673 Store.empty b
 end.
Definition displacement b:=if decode b is Some f then offset f b else zeros 64.
Section Observed.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation z:=(C.current_values st).
Lemma test f:ForwardNodes.CSRRead.enabled z (gate_id f)=CSRPortPCWordValid.CSRPortPCWordValid.lit f (Store.acc 19145%num z).
Proof.
 rewrite /ForwardNodes.CSRRead.enabled (CSRPortPCPattern.CSRPortPCPattern.compare snap f) /CSRPortPCWordValid.CSRPortPCWordValid.lit.
 by case:(_ == _).
Qed.
Lemma decoded:CSRPortPCSlot.CSRPortPCSlot.row z=decode (Store.acc 19145%num z).
Proof.
 rewrite /CSRPortPCSlot.CSRPortPCSlot.row /decode.
 have E65014:ForwardNodes.CSRRead.enabled z 65014%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BEQ (Store.acc 19145%num z):=test BEQ.
 have E64988:ForwardNodes.CSRRead.enabled z 64988%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BNE (Store.acc 19145%num z):=test BNE.
 have E64962:ForwardNodes.CSRRead.enabled z 64962%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BLT (Store.acc 19145%num z):=test BLT.
 have E64936:ForwardNodes.CSRRead.enabled z 64936%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BGE (Store.acc 19145%num z):=test BGE.
 have E64910:ForwardNodes.CSRRead.enabled z 64910%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BLTU (Store.acc 19145%num z):=test BLTU.
 have E64884:ForwardNodes.CSRRead.enabled z 64884%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BGEU (Store.acc 19145%num z):=test BGEU.
 have E65191:ForwardNodes.CSRRead.enabled z 65191%num=CSRPortPCWordValid.CSRPortPCWordValid.lit JAL (Store.acc 19145%num z):=test JAL.
 have E56163:ForwardNodes.CSRRead.enabled z 56163%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BEQZ (Store.acc 19145%num z):=test BEQZ.
 have E56106:ForwardNodes.CSRRead.enabled z 56106%num=CSRPortPCWordValid.CSRPortPCWordValid.lit BNEZ (Store.acc 19145%num z):=test BNEZ.
 have E56275:ForwardNodes.CSRRead.enabled z 56275%num=CSRPortPCWordValid.CSRPortPCWordValid.lit CJ (Store.acc 19145%num z):=test CJ.
 by rewrite E65014 E64988 E64962 E64936 E64910 E64884 E65191 E56163 E56106 E56275.
Qed.
Lemma immediate b f:
 is_zero (Store.acc 11610%num z)=false ->CSRPortPCSlot.CSRPortPCSlot.row z=Some f ->
 Store.acc 19145%num z=b ->size b=32 ->Store.acc 52564%num z=offset f b.
Proof.
 move=> Live Row Word Width.
 have Pick:=CSRPortPCUniqueImmediate.CSRPortPCUniqueImmediate.chosen snap f
    (CSRPortPCSlot.CSRPortPCSlot.hit_row _ _ Row) (negbT Live).
 have Ref:Store.acc 19145%num z=low 32 b by rewrite -Width low_size.
 destruct f.
 - exact (CSRPortPCOffsetPair.CSRPortPCOffsetPair.reference snap (slot BEQ) Store.empty b Logic.eq_refl Pick Ref).
 - exact (CSRPortPCOffsetPair.CSRPortPCOffsetPair.reference snap (slot BNE) Store.empty b Logic.eq_refl Pick Ref).
 - exact (CSRPortPCOffsetPair.CSRPortPCOffsetPair.reference snap (slot BLT) Store.empty b Logic.eq_refl Pick Ref).
 - exact (CSRPortPCOffsetPair.CSRPortPCOffsetPair.reference snap (slot BGE) Store.empty b Logic.eq_refl Pick Ref).
 - exact (CSRPortPCOffsetPair.CSRPortPCOffsetPair.reference snap (slot BLTU) Store.empty b Logic.eq_refl Pick Ref).
 - exact (CSRPortPCOffsetPair.CSRPortPCOffsetPair.reference snap (slot BGEU) Store.empty b Logic.eq_refl Pick Ref).
 - exact (CSRPortPCOffsetPair.CSRPortPCOffsetPair.reference snap (slot JAL) Store.empty b Logic.eq_refl Pick Ref).
 - exact (CSRPortPCCompactBits.CSRPortPCCompactBits.reference snap CSRPortPCCompactBits.CSRPortPCCompactBits.BNEZ Store.empty b Pick Ref).
 - exact (CSRPortPCCompactBits.CSRPortPCCompactBits.reference snap CSRPortPCCompactBits.CSRPortPCCompactBits.BEQZ Store.empty b Pick Ref).
 - exact (CSRPortPCCompactBits.CSRPortPCCompactBits.reference snap CSRPortPCCompactBits.CSRPortPCCompactBits.JAL Store.empty b Pick Ref).
Qed.
Lemma taken b:
 is_zero (Store.acc 11610%num z)=false ->CSRPortPCDestination.CSRPortPCDestination.route z=Offset ->
 Store.acc 19145%num z=b ->size b=32 ->Store.acc 52564%num z=displacement b.
Proof.
 move=> Live Off Word Width.
 have [f Row]:=CSRPortPCSlot.CSRPortPCSlot.actual snap Off.
 have Dec:=decoded. rewrite Row Word in Dec.
 rewrite /displacement -Dec. exact (immediate b f Live Row Word Width).
Qed.
End Observed.
End PCInputClass.
Module PCInputRange.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCResolved.CSRPortPCResolved PCReservedEX.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition start_pc x:=pc (Store.acc 76112%num x).
Definition stride b:=if NBitsDef.extract 1 0 b!=[::true;true] then [::false;true;false] else [::false;false;true].
Definition sequential x:=PCPlusBoundary.safe (to_Zpos (Store.acc 76112%num x)) (to_Zpos (stride (encoded x))).
Definition reserved choices phase x:=
 PCReservedChoice.argument choices phase=low 39 (LoFirrtl.addB_ext (start_pc x) [::false;false;true]) /\
 sequential x.
Definition old tail index:=CSRPortRS1Bank.CSRPortRS1Bank.select (fun i=>RFJoint.before i tail) index.
Definition target x tail k:=
 let b:=encoded x in
 match k with
 |Offset=>C.fit (Fuint 64) (LoFirrtl.addB_ext (start_pc x) (PCInputClass.displacement b))
 |Jump|Call=>C.fit (Fuint 64) (old tail (NBitsDef.extract 11 7 b))
 |Indirect=>C.fit (Fuint 64) (LoFirrtl.addB_ext (C.fit (Fuint 64) (old tail (NBitsDef.extract 19 15 b)))
      (RFJointImmValue.immediate b))
 |_=>zeros 64
 end.
Definition selected x z tail:=PCJumpRange.within (target x tail (CSRPortPCDestination.CSRPortPCDestination.route z)).
Definition branch x:=if PCInputClass.decode (encoded x) is Some f
 then CSRPortPCPatternKind.CSRPortPCPatternKind.branch f else false.
Definition lifted x z tail:=
 PCFallThrough.branch z=branch x /\
 (PCPlusBoundary.bound z <->sequential x) /\
 (PCJumpRange.selected z tail <->selected x z tail) /\
 (forall choices phase,PCReservedEX.compatible choices phase z <->reserved choices phase x).
Section Observed.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Let snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
Lemma argument tail:is_zero (Store.acc 11610%num z)=false ->
 Store.acc 19147%num z=start_pc x ->Store.acc 19145%num z=encoded x ->
 PCJumpRange.argument z tail (CSRPortPCDestination.CSRPortPCDestination.route z)=target x tail (CSRPortPCDestination.CSRPortPCDestination.route z).
Proof.
 move=> Live Base Word.
 have W:size (encoded x)=32 by rewrite /encoded /CSRPortOpcode.CSRPortOpcode.instruction fit_uint_low size_low.
 have G:=CSRPortPCIndirectSlot.CSRPortPCIndirectSlot.actual z.
 case K:(CSRPortPCDestination.CSRPortPCDestination.route z) in G |- *;try reflexivity.
 - have Imm:=PCInputClass.taken snap _ Live K Word W.
   change (Store.acc 52564%num z=PCInputClass.displacement (encoded x)) in Imm.
   by rewrite /PCJumpRange.argument /target Base Imm.
 - have ID:Store.acc 26367%num z=NBitsDef.extract 11 7 (Store.acc 19145%num z):=
    CSRPortPCIndirectRS.CSRPortPCIndirectRS.call_index snap Live (negbTE G).
   by rewrite /PCJumpRange.argument /PCJumpRange.previous ID Word.
 - have ID:Store.acc 26367%num z=NBitsDef.extract 11 7 (Store.acc 19145%num z):=
    CSRPortPCIndirectRS.CSRPortPCIndirectRS.jump_index snap Live (negbTE G).
   by rewrite /PCJumpRange.argument /PCJumpRange.previous ID Word.
 have ID:Store.acc 26367%num z=NBitsDef.extract 19 15 (Store.acc 19145%num z):=
   CSRPortPCIndirectRS.CSRPortPCIndirectRS.full_index snap Live (negbTE G).
 have Imm:Store.acc 52564%num z=RFJointImmValue.immediate (Store.acc 19145%num z):=
   CSRPortPCIndirectValue.CSRPortPCIndirectValue.actual snap (negbT Live) G.
 by rewrite /PCJumpRange.argument /PCJumpRange.previous ID Imm Word.
Qed.
Theorem actual start xs past:
 RFObservation.logged choices start xs s2 (z::lane_store w::x::past) ->
 ordered (lane_store w::x::past) ->is_zero (Store.acc 11610%num z)=false ->
 is_zero (Store.acc 19315%num z)=true ->lifted x z (lane_store w::x::past).
Proof.
 move=> Log Order Live NoTrap.
 have Base:=proj1 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Order).
 rewrite /head (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back v w u Live) in Base.
 have Off:CSRPortData.CSRPortData.active z 19315%num=false by rewrite /CSRPortData.CSRPortData.active NoTrap.
 have [_ [Fetch _]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet snap Off.
 have Word:Store.acc 19145%num z=encoded x:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u (negbT Live) Fetch.
 have W:size (Store.acc 76112%num x)=39.
 { by rewrite /lane_store (path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)
    _ _ _ _ CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.p76112) fit_uint_low size_low. }
 have Bound:PCPlusBoundary.bound z <->sequential x.
 { have Bit:=CSRPortPCActualSize.CSRPortPCActualSize.size_bit snap.
   change (is_zero (Store.acc 19533%num z)=(NBitsDef.extract 1 0 (Store.acc 19145%num z)!=[::true;true])) in Bit.
   by rewrite /PCPlusBoundary.bound /PCPortReference.PCPortReference.inc Base
      (CSRPortPCSumWidth.CSRPortPCSumWidth.keep _ W) Bit Word. }
 have Decode:CSRPortPCSlot.CSRPortPCSlot.row z=PCInputClass.decode (Store.acc 19145%num z):=
   PCInputClass.decoded snap.
 split;first by rewrite /PCFallThrough.branch Decode Word.
 split;first exact Bound. split.
 - by rewrite /PCJumpRange.selected /selected (argument _ Live Base Word).
 move=> choices0 phase. rewrite /PCReservedEX.compatible /PCReservedChoice.plus_four Base.
 split;move=> [H K];[exact (conj H (proj1 Bound K))|exact (conj H (proj2 Bound K))].
Qed.
End Observed.
End PCInputRange.

Module PCInputBranch.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCSlot.CSRPortPCSlot
 CSRPortPCPattern.CSRPortPCPattern CSRPortPCPatternKind.CSRPortPCPatternKind
 CSRPortPCDecisionReference PCInputRange.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition bank z tail:=
 Store.acc 30773%num z=old tail (Store.acc 26367%num z) /\
 Store.acc 50550%num z=old tail (Store.acc 50496%num z) /\
 Store.acc 56181%num z=old tail (Store.acc 56167%num z) /\
 Store.acc 56124%num z=old tail (Store.acc 56110%num z).
Lemma read prior (Valid:RFJoint.proved prior) choices init start xs final u tail:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::tail) ->
 RFJointCycle.all_before prior tail ->bank u tail.
Proof.
 move=> Init Log Earlier.
 have Exec:=RFJointOperands.execution _ _ _ _ _ Log.
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [p [s [i [v [Log1 [_ [st1 [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 have Nonempty:=RFJointOperands.samples _ _ _ _ _ _ Log.
 have X0:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Hist) Nonempty.
 have Old:=RFJointReads.H.prior _ Valid _ _ _ _ _ _ _ Init Hist Log Earlier.
 have Std:=RFJointReads.read _ Valid _ _ _ _ _ _ _ _ _ Snap Init Hist Log Nonempty Earlier.
 have D:=CSRPortPCDecisionBank.Col 0%num 0%num 0%num (@Eref VarOrder.T 0%num) [::].
 have Left:=CSRPortPCDecisionBank.read Snap (hd D CSRPortPCDecisionBank.columns)
    ltac:(by left) _ Old X0.
 have Right:=CSRPortPCDecisionBank.read Snap (nth D CSRPortPCDecisionBank.columns 1)
    ltac:(right;by left) _ Old X0.
 rewrite U in Std Left Right.
 exact (conj (Std false) (conj (Std true) (conj Left Right))).
Qed.
Definition left_source f b tail:=low 64 (old tail (CSRPortPCDecisionDecode.expect1 f b)).
Definition right_source f b tail:=
 if compressed f then zeros 64 else low 64 (old tail (CSRPortPCDecisionDecode.expect2 f b)).
Definition decision f b tail:=
 CSRPortPCBranchPredicate.predicate (CSRPortPCTagTable.index_of f)
    (left_source f b tail) (right_source f b tail).
Definition take f b tail:=
 if CSRPortPCPatternKind.CSRPortPCPatternKind.branch f then decision f b tail else true.
Definition ordinary b tail:=
 if PCInputClass.decode b is Some f then take f b tail else false.
Section OBS.
Context {choices phase prev sample final} (u:edge_view choices phase prev sample final).
Local Notation z:=(lane_store u).
Let snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
Lemma agrees f tail:bank z tail ->is_zero (Store.acc 11610%num z)=false ->
 NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z=Some f -> CSRPortPCPatternKind.CSRPortPCPatternKind.branch f=true ->
 decision f (Store.acc 19145%num z) tail=
   CSRPortPCBranchPredicate.predicate (CSRPortPCTagTable.index_of f) (NutFixed.CSRPortPCSourcePrefix.CSRPortPCDecisionReference.lhs z f) (NutFixed.CSRPortPCSourcePrefix.CSRPortPCDecisionReference.rhs z f).
Proof.
 move=> [Left [Right [Prime Other]]] Live Row Flag.
 have On:=hit_row _ _ Row.
 have En:is_zero (Store.acc (RFJointSignature.gate (CSRPortPCDecisionIndex.key f)) z)=false.
 { rewrite (CSRPortPCDecisionIndex.mapped f Flag). exact (negbTE On). }
 rewrite /decision /left_source /right_source /CSRPortPCDecisionDecode.expect1 /CSRPortPCDecisionDecode.expect2.
 case Short:(compressed f).
 - have R:Store.acc (CSRPortPCDecisionInputs.left_id f) z=NBitsDef.extract 9 7 (Store.acc 19145%num z)++[::true;false]:=
      CSRPortPCDecisionIndex.short snap f Live En Short Flag.
   rewrite -R. destruct f;try discriminate Short;try discriminate Flag.
   + by rewrite /NutFixed.CSRPortPCSourcePrefix.CSRPortPCDecisionReference.lhs Prime.
   by rewrite /NutFixed.CSRPortPCSourcePrefix.CSRPortPCDecisionReference.lhs Other.
 have [A B]:=CSRPortPCDecisionIndex.standard snap f Live En Short.
 unfold lane_store in Left,Right |- *.
 rewrite -A -B -Left -Right. by destruct f;try discriminate Short;try discriminate Flag.
Qed.
Lemma row_value f tail:NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z=Some f ->
 ordinary (Store.acc 19145%num z) tail=take f (Store.acc 19145%num z) tail.
Proof.
 move=> Row. have H:NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z=PCInputClass.decode (Store.acc 19145%num z):=PCInputClass.decoded snap.
 by rewrite /ordinary -H Row.
Qed.
Lemma untaken tail:bank z tail ->is_zero (Store.acc 11610%num z)=false ->
 CSRPortTvalPrior.CSRPortTvalPrior.aligned z ->CSRPortPCDestination.CSRPortPCDestination.route z=Here ->
 ordinary (Store.acc 19145%num z) tail=false.
Proof.
 move=> Bank Live Aligned Here0.
 case R0:(NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z)=> [f|];last first.
 { have H:NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z=PCInputClass.decode (Store.acc 19145%num z):=PCInputClass.decoded snap.
   by rewrite /ordinary -H R0. }
 rewrite (row_value f tail R0) /take.
 case K:(CSRPortPCPatternKind.CSRPortPCPatternKind.branch f).
 - rewrite (agrees f tail Bank Live R0 K).
   exact (CSRPortPCDecisionReference.not_taken u f K (PCFallThrough.skipped _ _ Aligned R0 K Here0)).
 have No:PCFallThrough.branch z=false by rewrite /PCFallThrough.branch R0.
 have Off:=proj1 (PCNonTransfer.absent_gate _ Aligned Here0 No) f.
 have Hit:=negbTE (hit_row z f R0). by rewrite Off in Hit.
Qed.
Lemma taken tail:bank z tail ->is_zero (Store.acc 11610%num z)=false ->CSRPortPCDestination.CSRPortPCDestination.route z=Offset ->
 ordinary (Store.acc 19145%num z) tail=true.
Proof.
 move=> Bank Live Off. have [f R0]:=CSRPortPCSlot.CSRPortPCSlot.actual snap Off.
 rewrite (row_value f tail R0) /take.
 case K:(CSRPortPCPatternKind.CSRPortPCPatternKind.branch f);last reflexivity.
 rewrite (agrees f tail Bank Live R0 K). exact (CSRPortPCDecisionReference.compared u f R0 K Off).
Qed.
End OBS.
End PCInputBranch.
From NutFixed Require Import CSRPortPCCompactReg RFPortJointReadWord.
Module PCCompactLow.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 DecoderMaskSemantics.DecoderMaskSemantics RFJointSignature ForwardNodes.ForwardNodes
 CSRPortPCCompactReg.CSRPortPCCompactReg.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem present f:
 ~~is_zero (Store.acc (port f) s) ->
 (padded (value_bits f)==low 32 (andB (Store.acc 19145%num s) (padded test_bits))) /\
 extract 11 7 (Store.acc 19145%num s)<>zeros 5.
Proof.
 move=> On.
 have Em:=nodes snap _ _ (find_member _ (band f)).
 have Ec:=nodes snap _ _ (find_member _ (comp f)).
 have Len:size (value_bits f)<=32 by destruct f;reflexivity.
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (Logic.eq_refl true:size test_bits<=32) Logic.eq_refl (NutFixed.RFPortJointReadWord.RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (wire_id f) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ Len Logic.eq_refl Size T Ec.
 rewrite V fit_uint_low in Eq.
 have [A [B _]]:=RFJointBits.raw snap (pos f) 19145%num 11 7 (field f).
 have [D W]:=node_legacy _ _ _ _ _ _ _ (nodes snap _ _ (find_member _ (test f))) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn [L.type_of_fexpr ref lit] in W.
 have B0:Store.acc (pos f) s=extract 11 7 (Store.acc 19145%num s):=B.
 rewrite A B0 in W.
 have E:TE.vtyp (CSRPortPCCompactReg.CSRPortPCCompactReg.valid f) te=Fuint 1:=D.
 have H:TE.vtyp (gate_id f) te=Fuint 1:=proj1 Ec.
 have [_ Out]:=node_legacy _ _ _ _ _ _ _ (nodes snap _ _ (find_member _ (both f))) Logic.eq_refl.
 rewrite value_binary !value_ref in Out. cbn [L.type_of_fexpr ref lit] in Out. rewrite H E in Out.
 rewrite Out Eq in On.
 pose a:=(padded (value_bits f)==low 32 (andB (Store.acc 19145%num s) (padded test_bits))).
 change (is_true (~~is_zero (C.fit (Fuint 1) (andB (zext 0 [::a]) (zext 0 (Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.valid f) s)))))) in On.
 have Good:a /\ extract 11 7 (Store.acc 19145%num s)<>zeros 5.
 { rewrite !zext0 fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB in On.
   have Len1:=size_low 1 (Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.valid f) s).
   case Truth:a in On |- *.
   - split;first reflexivity. move=> X. by rewrite W X in On.
   exfalso. move:On Len1. by case:(low 1 (Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.valid f) s))=>[|[] [|x xs]]. }
 exact Good.
Qed.
End Actual.
End PCCompactLow.
Module PCInputJump.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCSlot.CSRPortPCSlot
 CSRPortPCPattern.CSRPortPCPattern CSRPortReturnBoundary.CSRPortReturnBoundary.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition test b (r:bits*bits):=r.2==low 32 (andB b r.1).
Definition compact b f:=test b (PCOpInverse.compact f) && (extract 11 7 b!=zeros 5).
Definition short b:=if compact b true then Call else if compact b false then Jump else Here.
Definition register b:=if test b PCOpInverse.indirect then Indirect else short b.
Definition other b tail:=
 if PCInputClass.decode b is Some f then (if PCInputBranch.take f b tail then Offset else Here)
 else register b.
Definition matches b cmd:=CSRPortCommandTable.CSRPortCommandTable.bits32 cmd==low 32 b.
Definition path b tail:=
 if matches b CSRPortCommandTable.CSRPortCommandTable.Mret then Machine
 else if matches b CSRPortCommandTable.CSRPortCommandTable.Sret then Supervisor
 else other b tail.
Definition clash (r q:bits*bits):=andB r.2 q.1!=andB q.2 r.1.
Lemma exclusive b r q:size r.1=32 ->size q.1=32 ->clash r q ->test b r=true ->test b q=false.
Proof.
 move=> A B Diff H. exact (negbTE (DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 b _ _ _ _ A B Diff H)).
Qed.
Lemma conflicts f k:clash (PCOpInverse.compact f) (PCOpInverse.entry k).
Proof. destruct f,k;vm_compute;reflexivity. Qed.
Lemma conflict_i k:clash PCOpInverse.indirect (PCOpInverse.entry k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma conflict_index f:clash (PCOpInverse.compact f) PCOpInverse.indirect.
Proof. destruct f;vm_compute;reflexivity. Qed.
Section OBS.
Context {choices phase prev sample final} (u:edge_view choices phase prev sample final).
Local Notation z:=(lane_store u).
Local Notation word:=(Store.acc 19145%num z).
Let snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
Lemma ordinary (r:bits*bits):size r.1=32 ->(forall f,clash r (PCOpInverse.entry f))->test word r=true ->
 PCInputClass.decode word=None.
Proof.
 move=> W Diff Yes. have H:NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z=PCInputClass.decode word:=PCInputClass.decoded snap.
 rewrite -H. case R0:(NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z)=>[f|];last reflexivity.
 have A:test word (PCOpInverse.entry f)=true:=CSRPortPCDecisionGate.match_at snap f (hit_row _ _ R0).
 have B:=exclusive word _ (PCOpInverse.entry f) W ltac:(by destruct f) (Diff f) Yes.
 by rewrite B in A.
Qed.
Lemma indirect:CSRRead.enabled z 65038%num=test word PCOpInverse.indirect.
Proof.
 have H:Store.acc 65038%num z=[::test word PCOpInverse.indirect]:=
   CSRPortPCIndirectHit.CSRPortPCIndirectHit.compare snap.
 rewrite /CSRRead.enabled H. by case:(test _ _).
Qed.
Lemma compact_off f:is_zero (Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.port f) z)=true ->
 compact word f=false.
Proof.
 move=> Gap. case Match:(compact word f);last reflexivity.
 have [/eqP H /eqP NE]:=andP Match.
 exact (False_ind _ (PCCompactPresent.impossible snap f H NE Gap)).
Qed.
Lemma compact_on f:~~is_zero (Store.acc (CSRPortPCCompactReg.CSRPortPCCompactReg.port f) z) ->
 compact word f=true.
Proof.
 move=> H.
 have [A B]:=PCCompactLow.present snap f H.
 apply/andP. split;first exact A. by apply/eqP.
Qed.
Lemma narrow f tail:CSRRead.enabled z (CSRPortPCCompactReg.CSRPortPCCompactReg.port f)=true ->
 other word tail=(if f then Call else Jump).
Proof.
 move=> On. have HC:=compact_on f On. have Q:=proj1 (andP HC).
 have Width:size (PCOpInverse.compact f).1=32 by destruct f.
 have S0:=ordinary _ Width (conflicts f) Q.
 have I0:=exclusive word _ PCOpInverse.indirect Width Logic.eq_refl (conflict_index f) Q.
 rewrite /other S0 /register I0 /short.
 destruct f;first by rewrite HC.
 have E:=exclusive word _ (PCOpInverse.compact true) Width Logic.eq_refl Logic.eq_refl Q.
 by rewrite HC /compact E.
Qed.
Lemma ordinary_class tail:PCInputBranch.bank z tail ->
 is_zero (Store.acc 11610%num z)=false -> CSRPortTvalPrior.CSRPortTvalPrior.aligned z ->
 PCCommandClass.code (CSRPortPCDestination.CSRPortPCDestination.route z)=None ->other word tail=CSRPortPCDestination.CSRPortPCDestination.route z.
Proof.
 move=> Bank Live Aligned.
 have Reg:=CSRPortPCIndirectSlot.CSRPortPCIndirectSlot.actual z.
 case Way:(CSRPortPCDestination.CSRPortPCDestination.route z) in Reg |- *;move=> NonRet;try discriminate NonRet;clear NonRet.
 - have Off:=PCInputBranch.untaken u tail Bank Live Aligned Way.
   rewrite /other. unfold PCInputBranch.ordinary in Off.
   case D:(PCInputClass.decode word) in Off |- *.
   + by rewrite Off.
   have Same:NutFixed.CSRPortPCSlot.CSRPortPCSlot.row z=None:=Logic.eq_trans (PCInputClass.decoded snap) D.
   have No:PCFallThrough.branch z=false by rewrite /PCFallThrough.branch Same.
   have [_ [J [A B]]]:=PCNonTransfer.absent_gate z Aligned Way No.
   by rewrite /register -indirect /CSRRead.enabled J /short (compact_off true A) (compact_off false B).
 - have Take:=PCInputBranch.taken u tail Bank Live Way.
   rewrite /other. unfold PCInputBranch.ordinary in Take.
   case D:(PCInputClass.decode word) in Take |- *;last discriminate.
   by rewrite Take.
 - exact (narrow true tail Reg).
 - exact (narrow false tail Reg).
 have H:test word PCOpInverse.indirect=true:=Logic.eq_trans (Logic.eq_sym indirect) Reg.
 by rewrite /other (ordinary PCOpInverse.indirect Logic.eq_refl conflict_i H) /register H.
Qed.
Theorem routed tail:PCInputBranch.bank z tail ->
 is_zero (Store.acc 11610%num z)=false ->CSRPortTvalPrior.CSRPortTvalPrior.aligned z ->
 CSRPortData.CSRPortData.active z 65837%num=false ->path word tail=CSRPortPCDestination.CSRPortPCDestination.route z.
Proof.
 move=> B Live A Legal. have Code:=PCCommandClass.classification u.
 have [Mret Sret]:=CSRPortCommandCommit.CSRPortCommandCommit.tags snap (negbT Live) Legal.
 rewrite /path /matches -Mret -Sret. case M:(machine z) in Code |- *.
 - by case:(CSRPortPCDestination.CSRPortPCDestination.route z) in Code |- *.
 case S0:(supervisor z) in Code |- *.
 - by case:(CSRPortPCDestination.CSRPortPCDestination.route z) in Code |- *.
 exact (ordinary_class tail B Live A Code).
Qed.
End OBS.
End PCInputJump.

Module PCInputTrap.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortDelegation.CSRPortDelegation
 CSRPortEventTrace.CSRPortEventTrace EventPortVector.EventPortVector
 EventPortSources.EventPortSources PCTrapDelivery.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition quiet x past:=~~raised (outgoing x past).
Definition selected x past:=test (bit6 (outgoing x past) (norm (Store.acc 76591%num x))) (Store.acc 76658%num x).
Definition vector x past:=PCVectorHistory.last_write (selected x past) past.
Definition sufficient x past:=
 let p:=PCCollision.increment x in
 (if CSRPortPCStride.CSRPortPCStride.four x then
    low 2 p=zeros 2 /\ high 37 p=low 37 (NBitsDef.extract 63 2 (vector x past))
  else selected x past=true -> nth false (vector x past) 1=false) /\
 PCJumpRange.within (vector x past).
Section Three.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Lemma resolve past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices p0 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 is_zero (Store.acc 11610%num z)=false ->
 CSRPortEventRequests.CSRPortEventRequests.checked x z (origin past) ->
 Store.acc 76658%num x=Store.acc 19164%num z ->
 CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RMedeleg p1 (Some s0) s1 ->
 quiet x past=is_zero (Store.acc 19315%num z) /\
 (is_zero (Store.acc 19315%num z)=false ->selected x past=~~is_zero (Store.acc 19152%num z)).
Proof.
 move=> EX WB Live Check Mode Prior.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have [Data Cause]:=CSRPortEventRequests.CSRPortEventRequests.priority _ _ _ Check (negbT Live).
 rewrite -(CSRPortEventRequests.CSRPortEventRequests.expanded v EX) in Data Cause.
 change (raised (outgoing x past)=raised (physical z)) in Data.
 change (cause (outgoing x past)=cause (physical z)) in Cause.
 split;first by rewrite /quiet Data -(reference_decision SU) negbK.
 move=> Fault.
 have Target:=CSRPortTrapDestination.CSRPortTrapDestination.routed SU (negbT Live) (negbT Fault).
 change (is_zero (Store.acc 19152%num z)=is_zero (Store.acc 19320%num z)) in Target.
 have Ref:=CSRPortDelegation.CSRPortDelegation.spec SU (physical z) (actual_flags SU).
 change (~~is_zero (Store.acc 19320%num z)=test (bit6 (physical z) (Store.acc 21023%num z))
     (Store.acc 19164%num z)) in Ref.
 have Old:=CSRPortStored.CSRPortStored.linked v w u CSRPortPhysical.CSRPortPhysical.RMedeleg
   Prior (CSRPortPCWarm.CSRPortPCWarm.warm v w u (negbT Live)) WB.
 have Y:=CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMedeleg.
 have Word:norm (Store.acc 76591%num x)=Store.acc 21023%num z:=Logic.eq_sym (Logic.eq_trans Y Old).
 by rewrite Target Ref /selected Word Mode /bit6 Cause.
Qed.
End Three.
End PCInputTrap.

Module PCShort.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCFuture.CSRPortPCFuture CSRPortPCSumWidth.CSRPortPCSumWidth
 CSRPortPCDestination.CSRPortPCDestination.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition prior x z phase s0 s1:=
 Store.acc 76658%num x=Store.acc 19164%num z /\
 CSRPortAnchors.CSRPortAnchors.prior phase s0 s1 /\
 forall r, CSRPortStored.CSRPortStored.prior r phase (Some s0) s1.
Definition sequential x past:=
 (CSRPortPCStride.CSRPortPCStride.four x=false ->
  PCInputRange.branch x=false -> ~PCHalfHistory.affected past) /\
 PCInputRange.sequential x.
Definition normal x past w k:=
 match k with
  | Here=>sequential x past
  | Offset | Call | Jump | Indirect=>PCJumpRange.within (PCInputRange.target x (w::x::past) k)
  | Supervisor=>PCEpcHistory.safe true past
  | Machine=>PCEpcHistory.safe false past
 end.
Definition trapping x z past:=
 if CSRPortPCStride.CSRPortPCStride.four x then
  PCVectorHistory.forced (PCCollision.increment x) z past
 else PCVectorHistory.ordinary z past.
Definition limits x z past w:=
 if is_zero (Store.acc 19315%num z) then normal x past w (CSRPortPCDestination.CSRPortPCDestination.route z) else trapping x z past.
Definition from_word choices phase x past w:=
 if PCInputTrap.quiet x past then
  let k:=PCInputJump.path (PCReservedEX.encoded x) (w::x::past) in
  let reserved:=match k with
   |Here=> if CSRPortPCStride.CSRPortPCStride.four x then false else
      (PCReservedEX.encoded x==CSRPortCommandTable.CSRPortCommandTable.bits32 CSRPortCommandTable.CSRPortCommandTable.Call)
      && (Store.acc 76658%num x==[::false;true])
   |_=>false end in
  if reserved then PCInputRange.reserved choices phase x else normal x past w k
 else PCInputTrap.sufficient x past.
Lemma route_word choices phase x z past w:
 PCInputTrap.quiet x past=is_zero (Store.acc 19315%num z) ->
 (is_zero (Store.acc 19315%num z)=false -> PCInputTrap.selected x past=~~is_zero (Store.acc 19152%num z)) ->
 (is_zero (Store.acc 19315%num z)=true ->
 PCInputJump.path (PCReservedEX.encoded x) (w::x::past)=CSRPortPCDestination.CSRPortPCDestination.route z) ->
 from_word choices phase x past w ->
 if PCReservedEX.selected x z then PCInputRange.reserved choices phase x else limits x z past w.
Proof.
 move=> Quiet Slot Hit. rewrite /from_word Quiet /PCReservedEX.selected /limits.
 case T:(is_zero (Store.acc 19315%num z));first by rewrite (Hit T).
 rewrite /PCInputTrap.sufficient /PCInputTrap.vector (Slot T) /trapping.
 rewrite /PCVectorHistory.forced /PCVectorHistory.ordinary /PCVectorHistory.target.
 case:(CSRPortPCStride.CSRPortPCStride.four x).
 - move=> [[L H] R0]. exact (conj L (conj H R0)).
 move=> [N Bound]. split;last exact Bound. move=> D. apply N. by rewrite D.
Qed.
Lemma pack x z past w phase s0 s1:
 (is_zero (Store.acc 19315%num z)=true -> low 16 (Store.acc 19145%num z)<>PCOriginMask.jr0) ->
 (canonical (CSRPortPCSequential.CSRPortPCSequential.advance z) <-> PCPlusBoundary.bound z) ->
 ((match CSRPortPCDestination.CSRPortPCDestination.route z with Offset|Call|Jump|Indirect=>True | _=>False end) ->
  (canonical (CSRPortPCJumpSources.CSRPortPCJumpSources.projected z) <-> PCJumpRange.selected z (w::x::past))) ->
 (~PCHalfHistory.affected past -> ~PCMarkerSource.affected past) ->
 (forall b,PCEpcHistory.safe b past <-> PCJumpRange.within (low 64 (CSRPortPCEpcTarget.CSRPortPCEpcTarget.epc x b))) ->
 CSRPortPCTrapReference.CSRPortPCTrapReference.reference z=PCVectorHistory.target z past ->
 (is_zero (Store.acc 19315%num z)=true -> PCInputRange.lifted x z (w::x::past)) ->
 PCReservedEX.selected x z=false ->prior x z phase s0 s1 ->limits x z past w -> PCFromEvents.remaining x z past phase s0 s1.
Proof.
 move=> Legal Range Targets CleanHalf Epc Vector Source AwayMode [Modes [Plain Full]]. rewrite /PCFromEvents.remaining /limits.
 case T:(is_zero (Store.acc 19315%num z)).
 - have Away: (low 16 (Store.acc 19145%num z)==PCOriginMask.jr0)=false
     by apply/eqP;exact (Legal T).
   have [Row [Stride [Taken _]]]:=Source T.
   unfold PCInputRange.selected in Taken.
   unfold normal. case Route:(CSRPortPCDestination.CSRPortPCDestination.route z) in Targets Taken |- *.
   + rewrite /sequential /PCFromEvents.normal /PCOriginMask.safe Away.
     move=> [Quiet Value]. split;last exact (proj2 Range (proj2 Stride Value)).
     move=> Four Branch. rewrite Row in Branch.
     split;last exact (CleanHalf (Quiet Four Branch)).
     exact (PCReservedEX.other _ _ AwayMode T Route Four).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> Q. exact (proj2 (Targets Logic.I) (proj2 Taken Q)).
   + move=> C0. split;first exact (Full _).
     exact (proj2 (PCJumpRange.exact_span _ (size_low 64 _)) (proj1 (Epc true) C0)).
   move=> C0. split;first exact (Full _).
   exact (proj2 (PCJumpRange.exact_span _ (size_low 64 _)) (proj1 (Epc false) C0)).
 unfold trapping. case:(CSRPortPCStride.CSRPortPCStride.four x).
 - move=> B. exact (PCJumpRange.collision _ _ (proj1 (PCVectorHistory.conflict _ _ _ Vector) B)).
 move=> Bound. split;first exact Modes. split;first by right;apply Full.
 split;last exact (PCJumpRange.trap _ (proj1 (PCVectorHistory.compatible _ _ Vector) Bound)). rewrite /CSRPortPCSources.saved.
 case:(is_zero (Store.acc 77999%num x));first exact (Full _). exact Plain.
Qed.
Definition limited (old:RFJoint.rule) choices inputs (bound:nat):=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 size xs<bound -> PCReservedChoice.ticket (lane_store v) (lane_store u) /\
 PCReservedChoice.suitable choices (F.Cycle (size prefix)) (lane_store u) \/
 PCFromEvents.remaining (lane_store v) (lane_store u) past (F.Cycle (size (rcons prefix i0))) s0 s1.
Definition routes (old:RFJoint.rule) choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 from_word choices (F.Cycle (size prefix)) (lane_store v) past (lane_store w).
Definition ledger (old:RFJoint.rule) choices inputs:=
 forall start prefix final rest past older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle (size prefix)) older i0 s0)
 (w:edge_view choices (F.Cycle (size (rcons prefix i0))) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size (rcons (rcons prefix i0) i1))) s1 i2 final),
 let xs:=rcons (rcons (rcons prefix i0) i1) i2 in
 ProtocolRun.initial_run choices inputs start ->samples inputs=cat xs rest ->
 RFObservation.logged choices start prefix older past ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons prefix i0))) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle (size (rcons (rcons prefix i0) i1))) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some final ->
 RFObservation.logged choices start xs final (lane_store u::lane_store w::lane_store v::past) ->
 RFJointCycle.all_before old (lane_store w::lane_store v::past) ->
 ordered (lane_store w::lane_store v::past) ->
 fires (lane_store w)=true ->later choices inputs start (lane_store u::lane_store w::lane_store v::past) ->
 forall small ret, generated_lo_run choices small=Some ret ->lo_assumptions_along choices small ->
 samples small=xs ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 ScopePCEntry.issued choices small ->ScopePCObservedFuture.source old choices small ->
 prior (lane_store v) (lane_store u) (F.Cycle (size (rcons prefix i0))) s0 s1.

Lemma smaller choices inputs start xs final stores:
 RFObservation.logged choices start xs final stores ->
 later choices inputs start stores ->size xs<size (samples inputs).
Proof.
 move=> Log [ys [rest [state [u [middle [Cut [Next _]]]]]]].
 rewrite Cut mathcomp.ssreflect.seq.size_cat (RFJointPC.length _ _ _ _ _ Log) (RFJointPC.length _ _ _ _ _ Next).
 change (is_true (size stores < (size (middle++stores)).+1+size rest)).
 rewrite addSn ltnS mathcomp.ssreflect.seq.size_cat.
 exact (leq_trans (leq_addl (size middle) (size stores)) (leq_addr (size rest) _)).
Qed.
Lemma lift_later choices inputs small start rest stores:
 samples inputs=cat (samples small) rest ->
 later choices small start stores ->later choices inputs start stores.
Proof.
 move=> Cut [ys [tail [state [u [middle [Split [Log Live]]]]]]].
 exists ys,(cat tail rest),state,u,middle.
 split;last exact (conj Log Live). by rewrite Cut Split -catA.
Qed.
Lemma lift_used choices inputs small start rest stores:
 samples inputs=cat (samples small) rest ->
 ScopePCEntry.used choices small start stores ->
 ScopePCEntry.used choices inputs start stores.
Proof.
 move=> Cut U. induction U as [xs tail final u w x past Split Log Live|y x past Use IH Hold].
 - refine (ScopePCEntry.Commit _ _ _ xs (cat tail rest) _ _ _ _ _ _ Log Live).
   by rewrite Cut Split -catA.
 exact (ScopePCEntry.Hold _ _ _ _ _ _ IH Hold).
Qed.
Lemma restrict_issue choices inputs small rest:
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 ScopePCEntry.issued choices inputs -> ScopePCEntry.issued choices small.
Proof.
 move=> Cut Init Issue start xs final y x past tail First Split Log U.
 refine (Issue start xs final y x past (cat tail rest) (proj1 (Init start) First) _ Log
    (lift_used _ _ _ _ _ _ Cut U)).
 by rewrite Cut Split -catA.
Qed.
Lemma shrink old choices inputs small rest bound:
 samples inputs=cat (samples small) rest ->
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start) ->
 size (samples small)<=bound ->
 limited old choices inputs bound -> PCFromEvents.local_cases old choices small.
Proof.
 move=> Cut Init Bound IH start prefix final tail past prev i0 s0 i1 s1 i2 v w u recorded First Split Pre EX Mid WB Log Earlier Order Fire Future.
 refine (IH start prefix final (cat tail rest) past prev i0 s0 i1 s1 i2 v w u
   (proj1 (Init start) First) _ Pre EX Mid WB Log Earlier Order Fire
   (lift_later _ _ _ _ _ _ Cut Future) (leq_trans (smaller _ _ _ _ _ _ Log Future) Bound)).
 by rewrite Cut Split -catA.
Qed.
Section Joint.
Variable old:RFJoint.rule.
Hypothesis Valid:RFJoint.proved old.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Front:ScopeIFUConflicts.avoided choices inputs.
Hypothesis Events:PCFromEvents.observed old choices inputs.
Hypothesis Ledger:ledger old choices inputs.
Hypothesis Routes:routes old choices inputs.
Theorem enough n:limited old choices inputs n.
Proof.
 induction n as [|n IH].
 - move=> start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Order Fire Future. by [].
 move=> start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Order Fire Future Bound.
 pose xs:=rcons (rcons (rcons prefix i0) i1) i2.
 have Positive:xs<>[::].
 { move=> Nil. have Bad:=f_equal (@size C.sample) Nil. by rewrite /xs size_rcons in Bad. }
 have [small [ret [SmallRun [SmallAlong [Eq First]]]]]:=
   PCStrictCut.prefix choices inputs result xs rest Run Along Split Positive.
 have Cut:samples inputs=cat (samples small) rest by rewrite Eq.
 have Le:size (samples small)<=n by rewrite Eq;exact Bound.
 have Short:=shrink _ _ _ _ _ _ Cut First Le IH.
 have SmallEvents:PCFromEvents.observed old choices small.
 { move=> base ys end0 tail history prior0 a state0 b state1 c e f g segment Begin Parts EarlierLog X M U Full Prior Ord Fire0 Future0.
   refine (Events base ys end0 (cat tail rest) history prior0 a state0 b state1 c e f g
      (proj1 (First base) Begin) _ EarlierLog X M U Full Prior Ord Fire0 (lift_later _ _ _ _ _ _ Cut Future0)).
   by rewrite Cut Parts -catA. }
 have SmallCases:=PCFromEvents.checked old Valid choices small ret SmallRun SmallEvents Short.
 have Traps:=CSRPortIFUFuture.CSRPortIFUActual.traps choices inputs Along.
 have Fragments:=ScopeIFUConflicts.derive choices inputs result Run Traps Front.
 have Issue:=restrict_issue _ _ _ _ Cut First
   (ScopeIFUSuccessor.issue choices inputs result Run Traps Fragments).
 have Resolved:=CSRPortPCSources.derive old (CSRPortPCIndirectLeft.CSRPortPCIndirectLeft.base old Valid)
    (CSRPortPCDecisionRead.aligns old Valid) choices small ret SmallRun SmallCases.
 have Source:=ScopePCObservedFuture.derive old choices small Issue
   (ScopePCFlowCases.derived old choices small ret SmallRun Issue Resolved).
 have Prior:=Ledger start prefix final rest past prev i0 s0 i1 s1 i2 v w u Init Split
   Pre EX Mid WB Log Earlier Order Fire Future small ret SmallRun SmallAlong Eq First Issue Source.
 have Clear:is_zero (Store.acc 19315%num (lane_store u))=true ->
    low 16 (Store.acc 19145%num (lane_store u))<>PCOriginMask.jr0.
 { move=> No.
   have Live:=CSRPortPCRegular.CSRPortPCRegular.active _ _ _ _ _ _ _ Log Fire.
   have Off:CSRPortData.CSRPortData.active (lane_store u) 19315%num=false
     by rewrite /CSRPortData.CSRPortData.active No.
   have [_ [Fetch _]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Off.
   have Ref:=CSRPortCommandCommit.CSRPortCommandCommit.actual v w u (negbT Live) Fetch.
   have EarlierLog:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
   have EarlierCut:samples inputs=cat (rcons prefix i0) (i1::i2::rest)
     by rewrite Split /recorded !cat_rcons.
   have Legal:=PCNoJR.selected _ _ _ _ _ _ _ _ Init Along EarlierCut EarlierLog
      (proj1 (CSRPortPCObserved.CSRPortPCObserved.entry v w u Fire)).
   rewrite Ref /CSRPortOpcode.CSRPortOpcode.instruction
     ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
     -(@low_as_extract 32 _ (Logic.eq_refl true)) !(low_low _ (Logic.eq_refl true:16<=32)).
   exact Legal. }
 have Live:=CSRPortPCRegular.CSRPortPCRegular.active _ _ _ _ _ _ _ Log Fire.
 have Span:=PCPlusBoundary.observed v w u _ _ _ Log Order Live.
 have SourceFields:=PCInputRange.actual v w u _ _ _ Log Order Live.
 have Class:is_zero (Store.acc 19315%num (lane_store u))=true ->
    PCInputJump.path (PCReservedEX.encoded (lane_store v))
      (lane_store w::lane_store v::past)=CSRPortPCDestination.CSRPortPCDestination.route (lane_store u).
 { move=> NoTrap.
   have Off:CSRPortData.CSRPortData.active (lane_store u) 19315%num=false
     by rewrite /CSRPortData.CSRPortData.active NoTrap.
   have [_ [Fetch Legal]]:=CSRPortCommandCommit.CSRPortCommandCommit.quiet (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Off.
   have Ref:Store.acc 19145%num (lane_store u)=PCReservedEX.encoded (lane_store v):=
     CSRPortCommandCommit.CSRPortCommandCommit.actual v w u (negbT Live) Fetch.
   have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Pre.
   have Parts:samples inputs=cat prefix (i0::i1::i2::rest) by rewrite Split /recorded !cat_rcons.
   have Actual:=CSRPortAlignHistory.CSRPortAlignHistory.actual choices inputs result Run
     start prefix i0 i1 i2 rest prev s0 s1 final v.
   rewrite -(size_rcons prefix i0) -(size_rcons (rcons prefix i0) i1) in Actual.
   have PC:=PCFromEvents.even choices inputs result Run start prefix final rest past prev i0 s0 i1 s1 i2 v w u
      Init Split Pre EX Mid WB Log Order (negbT Live).
   have Aligned:=Actual w u Init Parts Trace EX Mid WB (PCFallThrough.matched u (negbT Live) PC).
   rewrite -Ref. exact (PCInputJump.routed u _ (PCInputBranch.read old Valid _ _ _ _ _ _ _ Init Log Earlier) Live Aligned Legal). }
 have RawLimits:=Routes start prefix final rest past prev i0 s0 i1 s1 i2 v w u
   Init Split Pre EX Mid WB Log Earlier Order Fire Future.
 have Window:=Events start prefix final rest past prev i0 s0 i1 s1 i2 v w u
   Init Split Pre EX Mid WB Log Earlier Order Fire Future.
 have [Quiet Slot]:=PCInputTrap.resolve v w u past EX WB Live Window (proj1 Prior)
   (proj2 (proj2 Prior) CSRPortPhysical.CSRPortPhysical.RMedeleg).
 have Limits:=route_word _ _ _ _ _ _ Quiet Slot Class RawLimits.
 case Chosen:(PCReservedEX.selected (lane_store v) (lane_store u)) in Limits.
 - left.
   have Old:=RFObservation.append _ _ _ _ _ _ _ _ Pre EX (view_root v).
   have No:is_zero (Store.acc 19315%num (lane_store u))=true.
   { rewrite /PCReservedEX.selected in Chosen.
     by case E:(is_zero (Store.acc 19315%num (lane_store u))) in Chosen |- *. }
   have [_ [_ [_ Selected]]]:=SourceFields No.
   exact (PCReservedEX.permit v w u _ _ _ Init Old Window Live Chosen Span
      (proj2 (Selected choices (F.Cycle (size prefix))) Limits)).
 right.
 have OldRS1:=PCJumpRange.old_read _ Valid _ _ _ _ _ _ _ Init Log Earlier.
 exact (pack _ _ _ _ _ _ _ Clear Span
   (PCJumpRange.address (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) _ OldRS1)
   (PCHalfHistory.reduce _ _ _ _ _ _ _ _ _ _ _ Run Init Split Log)
   (PCEpcHistory.surviving _ _ _ prefix _ _ _ _ v Init Pre)
   (PCVectorHistory.address v w u _ _ _ _ Init Pre WB (negbT Live)
     (proj1 (proj2 Prior)) (proj2 (proj2 Prior) CSRPortPhysical.CSRPortPhysical.RMtvec))
   SourceFields Chosen Prior Limits).
Qed.
Theorem derive:PCFromEvents.local_cases old choices inputs.
Proof.
 move=> start prefix final rest past prev i0 s0 i1 s1 i2 v w u recorded Init Split Pre EX Mid WB Log Earlier Order Fire Future.
 exact (enough (size (samples inputs)) start prefix final rest past prev i0 s0 i1 s1 i2 v w u
  Init Split Pre EX Mid WB Log Earlier Order Fire Future (smaller _ _ _ _ _ _ Log Future)).
Qed.
End Joint.
End PCShort.

From Coq Require Import Lia.
Module PCFragmentCriterion.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ActualFlatEdgeView ActualRegisterLane CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFPulse.CSRPortPCIBFPulse
 CSRPortIFUOffsets.CSRPortIFUOffsets CSRPortIFUAlignment.CSRPortIFUAlignment
 CSRPortIFUFire.CSRPortIFUFire CSRPortIFUSuccessor.CSRPortIFUSuccessor
 CSRPortIFUConflicts.CSRPortIFUConflicts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* A held dequeue keeps the same 8-byte region. A 32-bit instruction
   crossing offset six cannot finish at offset two in that same region,
   including at the 39-bit wrap. *)
Lemma crossing h:
 size h=36 ->
 put (CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc (put ([::false;true;true]++h)) 4)
 <> [::false;true;false]++h.
Proof.
 move=> Size. have Width:size ([::false;true;true]++h)=39 by rewrite size_cat Size.
 have Fit:put ([::false;true;true]++h)=[::false;true;true]++h.
 { by rewrite /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -Width low_size. }
 rewrite Fit /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 change (low 39 (LoFirrtl.addB_ext ([::false;true;true]++h) [::false;false;true]) <>
   [::false;true;false]++h).
 move=> Eq. have Bad:=f_equal to_Zpos (Logic.eq_sym Eq).
 rewrite to_Zpos_cat -(to_Zpos_mod_pow2 _ 39) LoFirrtl.to_Zpos_addB_ext to_Zpos_cat in Bad.
 change (2+to_Zpos h*8=(6+to_Zpos h*8+4) mod 549755813888)%Z in Bad.
 rewrite Z.mod_eq in Bad;lia.
Qed.
Lemma stuck choices inputs result start xs final rest y past:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 fire y=true ->
 PCDeferredOrigin.waiting choices inputs start y past -> ~ fragments Wait y.
Proof.
 move=> Run Stable Init Split Log Fire
  [x [pre [post [n [Eq [Here [Before [W [Clean [E [No [Saved [Queue _]]]]]]]]]]]]].
 have [p [prev [i [v [Tail [Y [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 subst y.
 have Live:=proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) Fire).
 have Head:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Stable _ _ _ _ _ _ Init Split Log Live.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 rewrite Eq in Tail.
 have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _ (x::pre) post _ _ _ Cut Tail.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Left Old.
 have [q0 [older [k [w [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst x. have Enter:=proj2 (andP E).
 have Base:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Stable _ _ _ _ _ _ Init Left Old Enter.
 have Stayed:Store.acc 81781%num (lane_store v)=Store.acc 81781%num (lane_store w).
 { rewrite -Head. unfold queued in Queue. unfold deq in No.
   rewrite Queue. cbn [CSRPortIFURequests.CSRPortIFURequests.address].
   by rewrite W Clean No. }
 have [old [remain [_ Both]]]:=CSRPortPCFetchWalk.CSRPortPCFetchWalk.read w _ Rep Enter.
 have Size:size (Store.acc 81781%num (lane_store w))= 39.
 { have First:=f_equal (@fst bits bits) Both. cbn [fst CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload] in First.
   by rewrite First /CSRPortPCFetchWalk.CSRPortPCFetchWalk.key ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Six:=CSRPortIFUCrossLatch.CSRPortIFUCrossLatch.current w n Before Here Size Clean
    ltac:(by rewrite E orbT).
 cbn [fragments]. rewrite Saved Six Stayed.
 apply crossing. by rewrite /region size_extract.
Qed.
Theorem exact_windows choices inputs result:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 (ScopeIFUConflicts.avoided choices inputs <-> ScopeIFUSuccessor.applicable choices inputs).
Proof.
 move=> Run Stable. split;first exact (ScopeIFUConflicts.derive _ _ _ Run Stable).
 move=> Good start y x past src pre event prior m Window Rank Use Mode Risk.
 have OK:=Good start y x past src pre event prior m Window Rank Use Mode.
 destruct m.
 - move:Risk=>[Advance [Pop [Bad _]]]. exact (Bad (OK Advance Pop)).
 - move:Risk=>[Advance [Pop [Bad _]]]. exact (Bad (OK Advance Pop)).
 - move:Window=>[xs [final [rest [Init [Split [Log [Owner [wait [Eq [_ [_ [_ Fire]]]]]]]]]]]].
   have [q [st [r [Left Old]]]]:=CSRPortIFUSuccessor.CSRPortIFUSuccessor.logged _ _ _ _ _ _ _ _ _ _ _ Split Log Owner.
   rewrite Eq in Old.
   have [p [st0 [r0 [Cut At]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix
      _ _ _ (event::prior) (src::wait) _ _ _ Left Old.
   exact (stuck _ _ _ _ _ _ _ _ _ Run Stable Init Cut At Fire Risk OK).
 move:Risk=>[[a [post [prefix [_ [_ [_ [_ Miss]]]]]]] Saved].
 apply Miss. exact (Logic.eq_trans (Logic.eq_sym Saved) OK).
Qed.
End PCFragmentCriterion.
From NutFixed Require CSRPortStatusPolicy.
Module PCModeWitness.
Import CSRPortModeLogic.CSRPortModeLogic CSRPortALU.CSRPortALU
 CSRPortStatusPolicy.CSRPortStatusPolicy CSRPortData.CSRPortData.
(* These are evaluations of the existing single-write and mode-update
   functions.  No claim is made about reaching all three instructions. *)
Definition before:=zeros 11 ++ [::true;true] ++ zeros 51.
Definition source:=zeros 12 ++ [::true] ++ zeros 51.
Definition replacement:=Machine (Slots (Replace source) Inactive Inactive Inactive Inactive Inactive).
Theorem write:
 permitted_source before replacement /\
 candidate before replacement=source /\ CSRPortStatusPolicy.CSRPortStatusPolicy.reference before replacement=source /\
 mpp (candidate before replacement)=[::false;true] /\
 mpp (CSRPortStatusPolicy.CSRPortStatusPolicy.reference before replacement)=[::false;true].
Proof. vm_compute. repeat split. Qed.
Theorem mret_pair x y:
 active x 76042%num=false ->active x 77895%num=false ->
 active x 78033%num=false ->active x 78131%num=false ->active x 78233%num=true ->
 active y 10444%num=false ->active y 11610%num=true ->active y 19315%num=false ->
 ms y=true ->
 Store.acc 76599%num x=candidate before replacement ->Store.acc 21061%num y=CSRPortStatusPolicy.CSRPortStatusPolicy.reference before replacement ->
 dut x=[::false;true] /\ CSRPortModeLogic.CSRPortModeLogic.reference y=[::false;true].
Proof.
 move=> D T U S M R V X Hit Old Left.
 have [_ [_ [_ [First Second]]]]:=write.
 rewrite /dut /CSRPortModeLogic.CSRPortModeLogic.reference /normal D T U S M R V X Hit Old Left.
 exact (conj First Second).
Qed.
End PCModeWitness.

Module PCBackwards.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFResult.CSRPortPCIBFResult
 CSRPortPCIBFBridge.CSRPortPCIBFBridge CSRPortPCProtocol.CSRPortPCProtocol
 CSRPortIFUFire.CSRPortIFUFire CSRPortIFUSuccessor.CSRPortIFUSuccessor
 ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition cursor m x past:=match m with
 | Idle=>queued past
 | Extra=>NutFixed.CSRPortIFUOffsets.CSRPortIFUOffsets.slice (Store.acc 86760%num x) (queued past)
 | _=>Store.acc 86756%num x end.
Definition consistent x past:=forall m, Store.acc 86762%num x=code m ->
 end_pc past=pc (put (cursor m x past)).
Lemma cancel (a b c:bits): a++b= a++c -> b=c.
Proof. induction a as [|h a IH];first by []. move=> E. injection E as Tail. exact (IH Tail). Qed.
Lemma recover a b:pc (put a)=pc (put b) ->put a=put b.
Proof.
 move=> E. have K:=f_equal (low 39) E.
 have Width x:size (put x)= 39 by rewrite /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 by rewrite !(CSRPortPCSumWidth.CSRPortPCSumWidth.keep _ (Width _)) in K.
Qed.
Lemma origin {choices phase previous sample states} (v:edge_view choices phase previous sample states)
 m past:let x:=lane_store v in
 Store.acc 86762%num x=code m -> clear x=false ->
 queued past=Store.acc 81781%num x ->
 address x=pc (put (cursor m x past)).
Proof.
 move=> x Mode Clean Head.
 have P:=current_pc (ActualEdgeSnapshot.snap v) _ Mode Clean.
 change (Store.acc 86767%num x=put (record_pc m x)) in P.
 rewrite /address P /put fitted_twice.
 destruct m;cbn [record_pc cursor].
 - by rewrite Head.
 - by rewrite Head /CSRPortPCIBFPorts.CSRPortPCIBFPorts.extra three.
 - reflexivity.
 reflexivity.
Qed.
(* A stall either holds the queue head or snapshots the current PC in
   specialPCR. In either case a later equality can be pulled backwards. *)
Lemma stationary {choices phase previous sample states} (v:edge_view choices phase previous sample states)
 m y past:let x:=lane_store v in
 Store.acc 86762%num x=code m ->cold x=false ->clear x=false ->fire x=false ->
 transfer m x y ->routing m x ->
 (need x=true ->queued past=Store.acc 81781%num x) ->
 consistent y (x::past) -> consistent x past.
Proof.
 move=> x Mode Warm Clean No [State [Offset [Saved _]]] Route Head Good n Code.
 have Same:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym Code) Mode). subst n.
 have E:=Good _ State.
 have H:end_pc (x::past)=end_pc past by cbn [end_pc];rewrite Warm Clean;unfold fire in No;rewrite No.
 rewrite H in E.
 case Here:(here m).
 - case Trigger:(jumping x || special x).
   + have New:here (evolve m x)=false.
     { destruct m;try discriminate Here;rewrite /evolve /ordinary;move:Trigger;
       by case:(jumping x);case:(special x). }
     have Tagged:cursor (evolve m x) y (x::past)=Store.acc 86756%num y
       by move:New;case:(evolve m x).
     have SetPC:save m x=Store.acc 86767%num x
       by destruct m;try discriminate Here;rewrite /save Trigger.
     rewrite Tagged Saved SetPC /put fitted_twice in E.
     exact (Logic.eq_trans E (origin v m past Mode Clean (Head ltac:(by rewrite /need Trigger orbT)))).
   have F0:=negbT Trigger. rewrite negb_or in F0. have [J S0]:=andP F0.
   have Pop:=pop_off _ _ Route No (negbTE J) (negbTE S0).
   have Rest:queued (x::past)=queued past.
   { unfold deq in Pop. rewrite /queued. cbn [CSRPortIFURequests.CSRPortIFURequests.address].
     by rewrite Warm Clean Pop. }
   have Stay:evolve m x=m by destruct m;try discriminate Here;
     rewrite /evolve /ordinary (negbTE J) (negbTE S0) /more /finish No.
   rewrite Stay in E. destruct m;try discriminate Here.
   + cbn [cursor] in E. by rewrite Rest in E.
   cbn [cursor] in E. rewrite Offset /tag /more No Rest in E.
   change (end_pc past=pc (put (slice (fit 3 (Store.acc 86760%num x)) (queued past)))) in E.
   by rewrite same in E.
 destruct m;try discriminate Here;rewrite /evolve No in E;cbn [cursor] in E;
   rewrite Saved /put fitted_twice in E;exact E.
Qed.
Lemma forced m x y past:
 here m=true ->jumping x=false -> special x=false ->
 more x=true ->deq x=true ->transfer m x y ->
 put (successor m x)=slice (CSRPortPCIBFOffset.CSRPortPCIBFOffset.advance x) (Store.acc 81781%num x) ->
 pc (put (successor m x))=pc (put (cursor (evolve m x) y (x::past))) ->
 cold x=false ->clear x=false ->
 region (Store.acc 81779%num x)=region (Store.acc 81781%num x).
Proof.
 move=> H J S0 More Pop [_ [Offset _]] Next E Warm Clean.
 have Mode:evolve m x=Extra by destruct m;try discriminate H;rewrite /evolve /ordinary J S0 More.
 have Save:tag m x=CSRPortPCIBFOffset.CSRPortPCIBFOffset.advance x by destruct m;try discriminate H;rewrite /tag More.
 have Q:=recover _ _ E. unfold deq in Pop.
 rewrite Mode /cursor Offset Save /queued in Q.
 cbn [CSRPortIFURequests.CSRPortIFURequests.address] in Q.
 have Width q p:put (slice (C.fit (Fuint 3) q) p)=slice q p
   by exact (Logic.eq_trans (CSRPortIFUOffsets.CSRPortIFUOffsets.trim (C.fit (Fuint 3) q) p) (same q p)).
 rewrite Warm Clean Pop Next Width in Q. symmetry. exact (cancel _ _ _ Q).
Qed.
Lemma outgoing {choices phase previous sample states} (v:edge_view choices phase previous sample states)
 m y past:let x:=lane_store v in
 Store.acc 86762%num x=code m ->cold x=false ->clear x=false ->fire x=true ->
 transfer m x y ->routing m x ->
 queued past=Store.acc 81781%num x ->
 size (Store.acc 81781%num x)= 39 ->size (Store.acc 81779%num x)= 39 ->
 (m=Jump -> ~fragments Jump x -> Store.acc 86754%num x=put (Store.acc 81781%num x)) ->
 consistent y (x::past) ->fragments m x.
Proof.
 move=> x Mode Warm Clean Fire Carry Route Head W P JumpCase Good.
 have Snap:=ActualEdgeSnapshot.snap v.
 have Out:=proj2 (CSRPortPCIBFResult.CSRPortPCIBFResult.pair Snap m Mode Clean).
 have Emit:forecast x=pc (put (successor m x)).
 { unfold x,lane_store,forecast,put. unfold put in Out. by rewrite Out fitted_twice. }
 have E:=Good _ (proj1 Carry).
 have Hit:=Fire. unfold fire in Hit. cbn [end_pc] in E. rewrite Warm Clean Hit Emit in E.
 case Here:(here m).
 - have No:jumping x || special x=false.
   { case X:(jumping x || special x);last reflexivity.
     by rewrite (exclusive Snap m Mode Here Clean X) in Fire. }
   have Z:=negbT No. rewrite negb_or in Z. have [J S0]:=andP Z.
   have Regular:more x=true ->deq x=true ->
     region (Store.acc 81779%num x)=region (Store.acc 81781%num x).
   { move=> More Pop.
     have [Done|Next]:=CSRPortIFUGoCases.CSRPortIFUGoCases.ordinary v m Mode Here Clean Fire.
     - by rewrite (proj2 Done) in More.
     exact (forced m _ _ _ Here (negbTE J) (negbTE S0) More Pop Carry
       (CSRPortIFUAddress.CSRPortIFUAddress.more_next v m Mode Here W (proj1 Next) More)
       E Warm Clean). }
   destruct m;try discriminate Here;exact Regular.
 have Eq:=recover _ _ E.
 have Offset:=proj1 (proj2 Carry).
 unfold routing,deq in Route. rewrite Fire /CSRPortIFUPull.CSRPortIFUPull.cross /CSRPortIFUPull.CSRPortIFUPull.normal Here in Route.
 unfold queued in Head. destruct m;try discriminate Here.
 - rewrite /evolve Fire /cursor Offset /tag Fire /queued in Eq.
   cbn [CSRPortIFURequests.CSRPortIFURequests.address] in Eq.
   rewrite Warm Clean /successor Route /CSRPortIFUPull.CSRPortIFUPull.gate Head in Eq.
   exact (Logic.eq_trans Eq (CSRPortIFUOffsets.CSRPortIFUOffsets.trim [::false;true;false] (Store.acc 81781%num x))).
 rewrite /evolve Fire /cursor /queued in Eq.
 cbn [CSRPortIFURequests.CSRPortIFURequests.address] in Eq.
 rewrite Warm Clean /successor Route /CSRPortIFUPull.CSRPortIFUPull.gate in Eq.
 unfold fragments. apply/eqP. apply/negPn/negP=> /eqP Bad.
 have Saved:=JumpCase Logic.eq_refl Bad. apply Bad.
 have Fitted a:size a= 39 ->put a= a.
 { move=> Size. by rewrite /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -Size low_size. }
 rewrite Saved (Fitted _ W) (Fitted _ W) (Fitted _ P) in Eq.
 exact (Logic.eq_trans Saved (Logic.eq_trans (Fitted _ W) Eq)).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Stable:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma back xs final rest y x past:
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 cold x=false ->clear x=false ->consistent y (x::past) ->
 if fire x then forall m,Store.acc 86762%num x=code m ->fragments m x
 else consistent x past.
Proof.
 move=> Split Log Warm Clean Good.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 have Carry:=CSRPortPCIBFStep.CSRPortPCIBFStep.observed v w m Bit Warm Clean Mode.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ CY Tail.
 have [h [t [b [At _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clean At.
 have Head:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Stable _ _ _ _ _ _ Init CY Tail.
 case Fire:(fire (lane_store v));last exact (stationary v _ _ _ Mode Warm Clean Fire Carry Route
    (fun Need=>Head (CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.requested v Need)) Good).
 move=> n Code. have Same:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym Code) Mode). subst n.
 have Live:=proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.snap v) Fire).
 have [old [rest0 [_ Both]]]:=CSRPortPCFetchWalk.CSRPortPCFetchWalk.read v _ Rep Live.
 have Size:size (Store.acc 81781%num (lane_store v))= 39.
 { have First:=f_equal (@fst bits bits) Both. cbn [fst CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload] in First.
   by rewrite First /CSRPortPCFetchWalk.CSRPortPCFetchWalk.key ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Size2:size (Store.acc 81779%num (lane_store v))= 39.
 { have Last:=f_equal (@snd bits bits) Both. cbn [snd CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload] in Last.
   by rewrite Last /CSRPortPCFetchWalk.CSRPortPCFetchWalk.key ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 apply (outgoing v _ _ _ Mode Warm Clean Fire Carry Route (Head Live) Size Size2);last exact Good.
 move=> J Bad. subst m.
 have [a [after [older [_ [_ [_ [_ [Saved _]]]]]]]]:=
   CSRPortIFUJumpHistory.CSRPortIFUJumpHistory.necessary _ _ _ Run Stable _ _ _ _ _ _ Init CY Tail Mode Warm Fire Bad.
 exact Saved.
Qed.
Lemma walk pre event prior:
 CSRPortIFUSuccessor.CSRPortIFUSuccessor.before pre event prior ->
 forall xs final rest src,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (src::pre) ->consistent src pre ->
 forall m,Store.acc 86762%num event=code m ->fragments m event.
Proof.
 move=> [wait [Eq [Quiet [Warm [Clean Hit]]]]]. subst pre.
 induction wait as [|x wait IH];move=> xs final rest src Split Log Good.
 - have H:=back _ _ _ _ _ _ Split Log Warm Clean Good. by rewrite Hit in H.
 cbn [all] in Quiet. have [Gap Q]:=andP Quiet.
 move:Gap. rewrite /gap negb_or. move/andP=>[/andP[A B] S0].
 have H:=back _ _ _ _ _ _ Split Log (negbTE A) (negbTE B) Good.
 rewrite (negbTE S0) in H.
 have [p [prev [i [v [Old [_ [Cut _]]]]]]]:=peel _ _ _ _ _ _ Log.
 exact (IH Q _ _ (i::rest) x ltac:(by rewrite Split Cut -cats1 -catA) Old H).
Qed.
End Run.
Theorem delivered_exact choices inputs result:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 (ScopeIFUConflicts.avoided choices inputs <-> ScopePCSelected.usable choices inputs).
Proof.
 move=> Run Stable.
 have [ToWindows FromWindows]:=PCFragmentCriterion.exact_windows _ _ _ Run Stable.
 split;first by move=> H;exact (ScopeIFUSuccessor.delivered _ _ _ Run Stable (ToWindows H)).
 move=> Good. apply FromWindows. move=> start y x past src pre event prior m.
 move=> [xs [final [rest [Init [Split [Log [Owner Early]]]]]]] Rank Use Mode.
 have Address:=Good _ _ _ _ _ _ _ _ _ Init Split Log Owner Rank Use.
 have [q [st [r [Left At]]]]:=CSRPortIFUSuccessor.CSRPortIFUSuccessor.logged _ _ _ _ _ _ _ _ _ _ _ Split Log Owner.
 refine (walk _ _ _ Run Stable _ Init _ _ _ Early _ _ _ _ Left At _ m Mode).
 move:Owner=>[_ [_ [_ [p [after [before0 [post [_ [_ [_ [_ [_ [_ [_ [Fresh Fired]]]]]]]]]]]]]]].
 rewrite /CSRPortPCSeat.CSRPortPCSeat.fresh negb_or in Fresh.
 have [_ Clear]:=andP Fresh.
 have [ps [prev [i [v [_ [Eq _]]]]]]:=peel _ _ _ _ _ _ At. subst src.
 have Live:=proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.snap v) Fired).
 have Head:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Stable _ _ _ _ _ _ Init Left At Live.
 move=> n Code. exact (Logic.eq_trans Address (origin v _ _ Code (negbTE Clear) Head)).
Qed.
End PCBackwards.

Module PCIssuedExact.
Import CheckerRows.CheckerRows CSRPortPCFIFO.CSRPortPCFIFO.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem exact_capture choices inputs result:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 (ScopeIFUConflicts.avoided choices inputs <-> ScopePCEntry.issued choices inputs).
Proof.
 move=> Run Stable.
 have [Deliver Necessary]:=PCBackwards.delivered_exact _ _ _ Run Stable.
 split;first by move=> H;exact (ScopePCSelected.issued _ _ _ Run (Deliver H)).
 move=> Issue. apply Necessary.
 move=> start xs final y x past rest src pre Init Split Log [Ready [Pop [Clean _]]] Rank Use.
 have [a [b [_ [Rank2 [Front Back]]]]]:=PCRanked.source _ _ _ Run _ _ _ _ _ _ _ Init Split Log Ready Pop Clean.
 have [X Y]:=PCRanked.unique _ _ _ _ _ Rank Rank2. subst a b.
 have Hit:=negbTE Pop.
 have Eq:=Issue _ _ _ _ _ _ _ Init Split Log Use Ready Hit.
 rewrite Front Back in Eq. exact (Logic.eq_sym Eq).
Qed.
End PCIssuedExact.

Module PCEventExact.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCEntry.CSRPortPCEntry CSRPortPCObserved.CSRPortPCObserved.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* No assumption about reference next-PC semantics in either direction. *)
Definition consecutive choices inputs:=
 forall start xs final u w x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->pending (x::past)=head w.
Lemma forward choices inputs:
 ScopePCEntry.issued choices inputs ->consecutive choices inputs.
Proof.
 move=> Issue start xs final u w x past rest Init Split Log Live.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [Old [W [Q _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Tail.
 have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 have Cut:samples inputs=cat q (j::i::rest) by rewrite Split P Q -!cats1 -!catA.
 have IH:=ScopePCEntry.history _ _ _ _ _ _ Issue Init Old _ Cut (ScopePCEntry.Commit _ _ _ _ _ _ _ _ _ _ Split Log Live).
 rewrite /head (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv (negbTE (Logic.eq_trans (proj1 (pulse wv uv)) Live))).
 exact (Logic.eq_sym (IH (entry xv wv uv Live))).
Qed.
Lemma back choices inputs start stores:
 consecutive choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 ScopePCEntry.used choices inputs start stores ->
 exists xs final,RFObservation.logged choices start xs final stores /\
 if stores is x::_ then ready x /\ pc (Store.acc 76112%num x)=pending stores else False.
Proof.
 move=> Trace Init Use.
 induction Use as [xs rest final u w x past Split Log Live | y x past Used IH Off].
 - have PC:=Trace _ _ _ _ _ _ _ _ Init Split Log Live.
   have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [q [prev1 [j [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have [r [prev2 [k [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
   subst u w x. exists q,prev1. split;first exact Old. split;first exact (entry xv wv uv Live).
   rewrite /head (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv (negbTE (Logic.eq_trans (proj1 (pulse wv uv)) Live))) in PC.
   exact (Logic.eq_sym PC).
 have [xs [final [Log [[On _] PC]]]]:=IH.
 have [p [prev [i [w [Tail [Y _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst y x.
 have [Stop Was]:=RFJointEntryHistory.previous v w Off On.
 exists p,prev. split;first exact Tail. split.
 - exact (conj Was (CSRPortPCFlush.CSRPortPCFlush.unflushed v w On)).
 rewrite [pending (_::_)]/pending (CSRPortPCFlush.CSRPortPCFlush.no_write v w Stop) (retain v w Off) in PC.
 exact PC.
Qed.
Lemma reverse choices inputs:
 consecutive choices inputs ->ScopePCEntry.issued choices inputs.
Proof.
 move=> Trace start xs final y x past rest Init Split Log Used Ready Hit.
 have [a [b [_ [_ Eq]]]]:=back _ _ _ _ Trace Init Used.
 have [p [prev [i [w [Tail [Y _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst y x.
 change (pc (Store.acc 76112%num (lane_store w))=
   if fires (lane_store w) then next (lane_store w) (lane_store v::past) else pending (lane_store v::past)) in Eq.
 rewrite (capture v w Hit) /next (proj2 Ready) in Eq. exact Eq.
Qed.
Theorem exact_front choices inputs result:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 (ScopeIFUConflicts.avoided choices inputs <-> consecutive choices inputs).
Proof.
 move=> Run Stable.
 have [ToIssued FromIssued]:=PCIssuedExact.exact_capture _ _ _ Run Stable.
 split;move=> H;[exact (forward _ _ (ToIssued H))|exact (FromIssued (reverse _ _ H))].
Qed.
End PCEventExact.

From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import CSRPortCursorBase CheckerRoutes CSRPortResetType CSRIdPredicates
 CSRPortPCSumWidth CSRPortLog.
Module PCOriginal.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCProtocol.CSRPortPCProtocol ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma compare_gate:S.lookup 10091%num S.table=Some true.
Proof. vm_compute. reflexivity. Qed.
Lemma gate_cast: ForwardNodes.CSRRead.hit 10657%num
 (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 9944%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma gate_body: ForwardNodes.CSRRead.hit 10091%num
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 10657%num) (@Econst VarOrder.T (Fuint 1) [::false])).
Proof. vm_compute. reflexivity. Qed.
Lemma clock_wire:check_wire S.table S.base 9944%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma clock_path:CheckerWiring.chain S.table S.base CheckerWiring.regs 1 10444%num 9944%num [::92073].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* IMCPC45ObservedFormatBoundary.enable_value with the current guard
   IDs and the canonical type table used by all_instances. *)
Lemma enable_value (s:Store.t) (valid reset_clear:bool):
 Store.acc 9959%num s=[::valid] -> Store.acc 10091%num s=[::reset_clear] ->
 C.value lo_assert_77_enable s S.canonical=[::valid&&reset_clear].
Proof.
 move=> Valid Reset.
 have TV:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have TR:=S.predicate_type _ compare_gate.
 rewrite /lo_assert_77_enable !value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn[LoFirrtl.type_of_fexpr]. rewrite TV TR Valid Reset.
 by destruct valid,reset_clear.
Qed.
Lemma checked_enable_type (types:TE.env):
 TE.vtyp 9959%num types=Fuint 1 -> TE.vtyp 10091%num types=Fuint 1 ->
 L.type_of_fexpr lo_assert_77_enable types=Fuint 1.
Proof. move=> TV TR. cbn [lo_assert_77_enable L.type_of_fexpr]. rewrite TV TR. reflexivity. Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma live:
 Store.acc 10444%num s=[::false] ->
 ~~is_zero (Store.acc 9959%num s)=true ->
 enabled PC_now choices phase st.
Proof.
 move=> Cold Hit.
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ gate_cast Logic.eq_refl.
 cbn [L.type_of_fexpr] in T,V. rewrite (wire snap _ _ clock_wire) in T V.
 change (TE.vtyp 10657%num te=Fuint 1) in T.
 change (Store.acc 10657%num s=C.fit (Fuint 1) (Store.acc 9944%num s)) in V.
 rewrite (path_value snap _ _ _ _ clock_path) in Cold.
 have [_ Gate]:=ForwardNodes.CSRRead.read snap _ _ gate_body Logic.eq_refl.
 rewrite value_binary value_ref value_literal in Gate. cbn [L.type_of_fexpr] in Gate.
 rewrite T V Cold in Gate.
 change (Store.acc 10091%num s=[::true]) in Gate.
 have [_ [word [_ Eq]]]:=S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left)).
 change (Store.acc 9959%num s=C.fit (L.type_of_fexpr
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 9943%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) word) in Eq.
 cbn [L.type_of_fexpr] in Eq.
 rewrite (wire snap _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire) in Eq.
 change (Store.acc 9959%num s=C.fit (Fuint 1) word) in Eq.
 have [b B]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit word.
 rewrite B in Eq. rewrite Eq in Hit.
 have Go:Store.acc 9959%num s=[::true] by rewrite Eq;move:Hit;destruct b.
 apply (proj2 (P.invalid_free_expr_true_iff_legacy choices phase [::] (F.PropertyEnable 77)
   lo_module_0_ports lo_module_0_stmts lo_assert_77_enable st Logic.eq_refl)).
 change (L.type_of_fexpr lo_assert_77_enable S.canonical=Fuint 1 /\
         C.value lo_assert_77_enable s S.canonical=[::true]).
 have Commit:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have G:=S.predicate_type _ compare_gate.
 split;last exact (enable_value _ _ _ Go Gate).
 exact (checked_enable_type S.canonical Commit G).
Qed.
(* PCOriginalComparisonView.comparison_equation, now at statement
   91783. The two wire types come from the verified row. *)
Lemma comparison_equation:
 Store.acc 10090%num s=[::Store.acc 9940%num s==Store.acc 10658%num s].
Proof.
 have Member:List.In PC_now rows.
 { change (List.In (target route_PC_now) rows).
   rewrite -all_targets. apply List.in_map. exact CSRPortPCResolved77.CSRPortPCResolved77.here. }
 have /andP [_ /andP [Left Right]]:=N.all_list_member _ _ _ _ checked Member.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
    (S.nodes snap _ _ (present PC_now Member)) Logic.eq_refl.
 cbn [driver body PC_now NutFixed.CheckerRows.CheckerRows.lhs NutFixed.CheckerRows.CheckerRows.rhs sink] in Value.
 have DW:TE.vtyp 9940%num te=Fuint 64:=wire snap _ _ Left.
 have RW:TE.vtyp 10658%num te=Fuint 64:=wire snap _ _ Right.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite DW RW in Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 have Routes:=N.all_list_member _ _ _ _ all_routes_checked CSRPortPCResolved77.CSRPortPCResolved77.here.
 have [Lft Rgt]:=routed_operands snap route_PC_now Routes.
 have SL:size (Store.acc (lhs PC_now) s)= 64 by rewrite Lft fit_uint_low size_low.
 have SR:size (Store.acc (rhs PC_now) s)= 64 by rewrite Rgt fit_uint_low size_low.
 rewrite SL SR maxnn subnn !zext0 in Value. exact Value.
Qed.
Lemma necessity:
 enabled PC_now choices phase st -> property PC_now choices phase states ->
 Store.acc 9940%num s=Store.acc 10658%num s.
Proof.
 move=> On Property.
 have H:=proj1 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts (number PC_now) choices phase (enable PC_now)
   (@Eref VarOrder.T (sink PC_now)) states nutcore_top_lookup nutcore_instance_free) Property.
 rewrite (S.root snap) in H.
 have Good:=proj2 (H On).
 change (Some (Store.acc 10090%num s)=Some [::true]) in Good.
 rewrite comparison_equation in Good.
 case E:(Store.acc 9940%num s==Store.acc 10658%num s) in Good;first exact (eqP E).
 discriminate Good.
Qed.
Theorem exact_sources:
 enabled PC_now choices phase st ->
 (lo_assert_backend_wbu_checker_checker_assert_10_77 choices phase states <->
  C.fit (Fuint 64) (Store.acc 8988%num s)=C.fit (Fuint 64) (Store.acc 11601%num s)).
Proof.
 move=> On.
 have InList:=CSRPortPCResolved77.CSRPortPCResolved77.here.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked InList.
 have [Left Right]:=routed_operands snap route_PC_now Checked.
 split;last by move=> Equal;apply (from_sources snap route_PC_now InList).
 move=> Prop77.
 have E:=necessity On Prop77.
 change (Store.acc (lhs (target route_PC_now)) s=Store.acc (rhs (target route_PC_now)) s) in E.
 rewrite Left Right in E. exact E.
Qed.
End Snap.
Lemma pending_fit past:C.fit (Fuint 64) (pending past)=pending past.
Proof.
 induction past as [|w past IH];first reflexivity.
 rewrite [pending (_::_)]/pending. case:(fires w);last exact IH. exact (pc_fit _).
Qed.
Lemma previous choices inputs result initial xs final rest w x past:
 generated_lo_run choices inputs=Some result ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices initial xs final (w::x::past) ->
 adjacent (x::past) -> targets (w::x::past) ->
 RFJointPC.cursor (w::x::past)=Some (pending (x::past)).
Proof.
 move=> Run Split Log Prior [Control Targets].
 have [p [prev [i [wv [Old [W [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [xv [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [Pre Eq]:=CSRPortPCAdjacency.CSRPortPCAdjacency.chain _ _ _ _ _ _ _ Run Old _ Cut Prior Targets.
 have Cold:=proj2 (CSRPortModeTime.CSRPortModeTime.sampled wv p rest Run Cut Eval).
 have Nonempty:(size p==0)=false by rewrite (RFJointPC.length _ _ _ _ _ Old).
 rewrite Nonempty in Cold.
 change (~~is_zero (Store.acc 10444%num (lane_store wv))=false) in Cold.
 subst w x.
 have [Before Value]:=CSRPortPCAdjacency.CSRPortPCAdjacency.step _ _ _ (negbFE Cold)
   (proj1 (pulse xv wv)) Pre (Eq ltac:(discriminate)) (proj1 Prior) Control.
 exact (Logic.eq_trans (cursor _ Before) Value).
Qed.
(* The checker equation itself is independent of any earlier PC or
   operand invariant. The width argument is the WB binding at 94132. *)
Theorem observed_value choices inputs result initial u w past:
 generated_lo_run choices inputs=Some result ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) (u::w::past) ->
 fires w=true ->
 (lo_assert_backend_wbu_checker_checker_assert_10_77 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
  <-> Store.acc 19147%num u=head w).
Proof.
 move=> Run Log Fired.
 have [p [prev [i [uv [Tail [U [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [_ [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Cut:samples inputs=cat p [::i] by rewrite P cats1.
 have Root:=view_root uv.
 have [st [te Snap]]:=S.observed choices inputs result Run.
 rewrite (S.root Snap) in Root. have H:=Some_inj Root. subst st.
 subst u w.
 have Enable:=Logic.eq_trans (proj2 (pulse wv uv)) Fired.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset uv _ _ p [::] Run Cut Eval.
 have Nonempty:(size p==0)=false by rewrite (RFJointPC.length _ _ _ _ _ Tail).
 rewrite Nonempty in Reset.
 have Cold:Store.acc 10444%num (lane_store uv)=[::false].
 { unfold lane_store in Reset |- *. rewrite (path_value Snap _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.master) Reset.
   reflexivity. }
 have [Left Right]:=exact_sources Snap (live Snap Cold Enable).
 have Commit:=CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ wv uv.
 have Arch:=path_value Snap _ _ _ _ RFJointPC.ref_path.
 change (Store.acc 8988%num (lane_store uv)=head (lane_store wv)) in Commit.
 unfold lane_store in Commit |- *.
 split.
 - move=> OK. have Equal:=Left OK.
   rewrite Commit -Arch /head pc_fit in Equal. exact (Logic.eq_sym Equal).
 move=> Next. apply Right. rewrite Commit -Arch Next /head pc_fit. reflexivity.
Qed.
Theorem observed_bits choices inputs result initial u w past:
 generated_lo_run choices inputs=Some result ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) (u::w::past) ->
 fires w=true ->
 (lo_assert_backend_wbu_checker_checker_assert_10_77 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
  <-> CSRPortPCSumWidth.CSRPortPCSumWidth.canonical (Store.acc 19147%num u) /\
      low 39 (Store.acc 19147%num u)=Store.acc 8319%num w).
Proof.
 move=> Run Log Fired.
 have E:=observed_value _ _ _ _ _ _ _ Run Log Fired.
 have [p [prev [i [uv [Tail _]]]]]:=peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [_ [W _]]]]]]:=peel _ _ _ _ _ _ Tail.
 have Width:size (Store.acc 8319%num w)= 39.
 { rewrite W /lane_store (path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap wv) _ _ _ _ PCPortQueue.PCPortQueue.wb).
   by rewrite fit_uint_low size_low. }
 exact (iff_trans E (CSRPortPCSumWidth.CSRPortPCSumWidth.same _ _ Width)).
Qed.
(* This equivalence is for the real enabled original assertion at the
   observed prefix. Targets ends at w. No correctness of u's own target,
   and no requirement on a later sample, appears here. *)
Theorem observed_now choices inputs result initial u w x past:
 generated_lo_run choices inputs=Some result ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) (u::w::x::past) ->
 adjacent (x::past) ->targets (w::x::past) ->fires w=true ->
 (lo_assert_backend_wbu_checker_checker_assert_10_77 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
  <-> pending (x::past)=head w).
Proof.
 move=> Run Log Earlier Targets Fired.
 have E:=observed_value _ _ _ _ _ _ _ Run Log Fired.
 have [p [prev [i [uv [Tail [_ [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p [::i] by rewrite P cats1.
 have Before:=previous _ _ _ _ _ _ _ _ _ _ Run Cut Tail Earlier Targets.
 have Ref:=RFJointPC.reference _ _ _ _ _ _ _ Log Before.
 rewrite pending_fit in Ref. by rewrite Ref in E.
Qed.
End PCOriginal.

Module PCPrefixExact.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency
 CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* Only the older target computations are used. For a failing capture
   with a second, compensating target error this premise need not hold. *)
Definition older_targets choices inputs:=
 forall start xs final u w x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->adjacent (x::past) ->targets (w::x::past).
Definition checked choices inputs:=
 forall start xs final u w x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->
 forall small ret, generated_lo_run choices small=Some ret ->
 samples small=xs ->ProtocolRun.initial_run choices small start ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (LoFormalCircuit.LoFormalCircuit.observation_phase small) (C.final_state ret).
Lemma replay choices small ret start xs final stores:
 generated_lo_run choices small=Some ret -> samples small=xs ->
 ProtocolRun.initial_run choices small start ->
 RFObservation.logged choices start xs final stores ->
 RFObservation.logged choices start (samples small) (C.final_state ret) stores.
Proof.
 move=> Run Eq Init Trace.
 have [st [other [_ [[initial [First Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 have Same:initial=start.
 { unfold ProtocolRun.initial_run in First,Init. exact (Some_inj (Logic.eq_trans (Logic.eq_sym First) Init)). }
 subst initial. rewrite -Eq in Trace.
 have E:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Trace Log.
 by rewrite E.
Qed.
Definition one choices inputs:=
 forall start xs final u w x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 fires w=true ->adjacent (x::past) ->pending (x::past)=head w.
Lemma steps choices inputs:
 one choices inputs ->forall start xs final stores,
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest ->adjacent (behead stores).
Proof.
 move=> Next start xs final stores Init Log.
 induction Log as [|prefix previous prior i states st Tail IH Eval Root].
 - move=> _ _. exact Logic.I.
 move=> rest Split.
 have Cut:samples inputs=cat prefix (i::rest) by rewrite Split -cats1 -catA.
 have Old:=IH _ Cut.
 have Whole:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval Root.
 destruct prior as [|w rest0];first exact Logic.I.
 split;last exact Old. move=> Live.
 destruct rest0 as [|x past].
 - have [q [prev [j [view [Trace [Eq _]]]]]]:=peel _ _ _ _ _ _ Tail.
   have Same:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Trace Logic.eq_refl).
   subst prev w. by rewrite (CSRPortPCObserved.CSRPortPCObserved.idle view _ Init) in Live.
 exact (Next _ _ _ _ _ _ _ _ Init Split Whole Live Old).
Qed.
Theorem exact_observations choices inputs result:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 older_targets choices inputs ->
 (ScopeIFUConflicts.avoided choices inputs <-> checked choices inputs).
Proof.
 move=> Run Along Targets.
 have Stable:=CSRPortIFUFuture.CSRPortIFUActual.traps choices inputs Along.
 have [Forward Back]:=PCEventExact.exact_front _ _ _ Run Stable.
 split.
 - move=> Safe start xs final u w x past rest Init Split Log Fire small ret Short Eq Initial.
   have Chain:=Forward Safe.
   have Step:one choices inputs.
   { move=> a b c d e f g h A B D E _. exact (Chain _ _ _ _ _ _ _ _ A B D E). }
   have [p [prev [i [uv [Tail [_ [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
   have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
   have Old:=steps _ _ Step _ _ _ _ Init Tail _ Cut.
   have Project:=replay _ _ _ _ _ _ _ Short Eq Initial Log.
   exact (proj2 (PCOriginal.observed_now _ _ _ _ _ _ _ _ Short Project Old
     (Targets _ _ _ _ _ _ _ _ Init Split Log Fire Old) Fire) (Chain _ _ _ _ _ _ _ _ Init Split Log Fire)).
 move=> Good. apply Back.
 have Step:one choices inputs.
 { move=> start xs final u w x past rest Init Split Log Fire Old.
   have Nonempty:xs<>[::].
   { move=> Nil. have Width:=RFJointPC.length _ _ _ _ _ Log. by rewrite Nil in Width. }
   have [small [ret [Short [_ [Eq Ret]]]]]:=PCStrictCut.prefix _ _ _ _ _ Run Along Split Nonempty.
   have Initial:=proj2 (Ret start) Init.
   have Project:=replay _ _ _ _ _ _ _ Short Eq Initial Log.
   exact (proj1 (PCOriginal.observed_now _ _ _ _ _ _ _ _ Short Project Old
      (Targets _ _ _ _ _ _ _ _ Init Split Log Fire Old) Fire)
      (Good _ _ _ _ _ _ _ _ Init Split Log Fire _ _ Short Eq Initial)). }
 move=> start xs final u w x past rest Init Split Log Fire.
 exact (proj1 (steps _ _ Step _ _ _ _ Init Log _ Split) Fire).
Qed.
End PCPrefixExact.

(* All 64 audited constants are explicit leaves of this product. *)
Definition pc_source_endpoints_assumption_audit :=
 ((((((@CSRPortPCPlainOp.routed,
 @CSRPortPCTagOverride.controls),
 (@CSRPortPCTagTable.standard,
 @CSRPortPCTagTable.full)),
 ((@CSRPortPCTagTable.small,
 @CSRPortPCTagTable.standard_fu),
 (@CSRPortPCTagTable.full_fu,
 @CSRPortPCTagTable.small_fu))),
 (((@CSRPortPCBranchPredicate.actual,
 @CSRPortPCDecisionGate.taken),
 (@CSRPortPCDecisionTypes.widths,
 @CSRPortPCDecisionReference.compared)),
 ((@CSRPortPCOperandRS.index,
 @CSRPortPCDecisionIndex.standard),
 (@CSRPortPCDecisionIndex.short,
 @CSRPortPCDecisionFields.left)))),
 ((((@CSRPortPCDecisionFields.right,
 @CSRPortPCDecisionIssue.issue),
 (@CSRPortPCReturnChoice.actual,
 @PCReferenceMux.selected)),
 ((@PCForwardRange.actual,
 @PCTrapDelivery.delivery),
 (@PCXRetControl.resolve,
 @PCCollision.effect))),
 (((@CSRPortPCSources.derive,
 @ScopePCEntry.history),
 (@PCDeferredOrigin.necessary,
 @CSRPortPCDecisionBank.read)),
 ((@CSRPortPCDecisionRead.aligns,
 @PCStrict.step),
 (@PCStrict.prior,
 @PCStrict.traps))))),
 (((((@PCStrict.through,
 @PCStrict.history),
 (@PCStrict.advance,
 @PCStrict.registers)),
 ((@PCStrict.source,
 @PCStrict.origins),
 (@PCStrictCut.prefix,
 @PCStrictCut.windows))),
 (((@PCStrictCut.origins,
 @CSRPortPCSourceEndpoint.assertion77),
 (@CSRPortPCSourceEndpoint.joint,
 @PCOpInverse.reverse)),
 ((@PCOpTable.invert,
 @PCMarkerSource.sequential_step),
 (@PCFromEvents.checked,
 @PCHalfHistory.reduce)))),
 ((((@PCEpcHistory.surviving,
 @PCVectorHistory.address),
 (@PCInputRange.actual,
 @PCInputBranch.read)),
 ((@PCInputBranch.taken,
 @PCInputBranch.untaken),
 (@PCInputJump.routed,
 @PCInputTrap.resolve))),
 (((@PCShort.derive,
 @PCFragmentCriterion.exact_windows),
 (@PCBackwards.delivered_exact,
 @PCIssuedExact.exact_capture)),
 ((@PCEventExact.exact_front,
 @PCOriginal.observed_bits),
 (@PCOriginal.observed_now,
 @PCPrefixExact.exact_observations)))))).
Print Assumptions pc_source_endpoints_assumption_audit.

(* Keep the qualified field used by the existing Batch consumer. *)
Module PCDeferredOrigin.
Definition waiting := @NutFixed.CSRPortPCSourcePrefix.PCDeferredOrigin.waiting.
End PCDeferredOrigin.
