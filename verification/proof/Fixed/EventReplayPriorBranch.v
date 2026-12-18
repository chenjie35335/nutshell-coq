From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortIllegal CSRPortLocal CSRPortALU CSRPortIdleControl CSRPortIdleWiring CSRPortSystemActive
 EventPortVector EventPortSources CSRPortTrapPulse CSRPortModeTime RFPortRun.
From NutFixed Require Import CSRPortAsyncBits CSRPortEventRequests MemoryExceptionRunScope RFPortJointWindow.
From NutFixed Require Import RFPortJointEventVisible EventPortCommit MemoryEventActual.
From NutFixed Require Import MemoryPayloadCausesISA EventReplayCauseInput.
From NutFixed Require Import EventReplayIssue.
From NutFixed Require Import EventReplayDemand.
From NutFixed Require Import RFPortStorage CSRPortReturnActive CSRPortCandidate CSRPortUnitRetire
 RFPortJointNoAGates RFPortJointWBResolution RFPortJointTrapDrop EventReplayHeads.
From NutFixed Require Import RFPortRun RFPortProduct RFPortJointTicket RFPortJointSignatureOne RFPortJointDestinationISA
 RFPortJointAlternate EventReplayPriorDrop EventReplayPriorNoWrite.
Module EventReplayPriorBranch.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortEventTrace.CSRPortEventTrace
 EventPortVector.EventPortVector EventPortSources.EventPortSources RFJointTicket RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition no_destination x y past:=
 writer y=None /\ rd y (RFJointDestinationISA.format y)=0 /\ write_target x=0 /\
 RFJointWBResolution.controls y x past /\ RFJointAlternate.fronts y x past.
Definition branch choices start path (_ _:C.circuit_state) final x y:=
 forall q past, RFObservation.logged choices start path final (y::q::x::past) ->
 active y 11610%num=true -> b3 (physical y)=true -> no_destination x y past.
Theorem recover choices inputs:
 windows choices inputs (EventReplayDemand.conditions choices) ->
 windows choices inputs (branch choices).
Proof.
 move=> D start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB q past Log Live Break.
 have Al:=EventReplayDemand.aligned _ _ D _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 have Raw:=D _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB q past Log.
 have Cause:=proj2 (proj1 Raw Live).
 have [NoneHere Rd]:=EventReplayPriorNoWrite.none (RFStorage.snapshot u) Break.
 have [_ [_ Drop]]:=EventReplayPriorDrop.suppressed v w u past (origin past) Al Live Cause Break.
 have [p [s [i0 [ev [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p' [s' [j0 [ev' [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Clear:=RFJointWBResolution.no_effect _ _ _ _ _ _ Old Drop.
 refine (conj NoneHere (conj Rd (conj Clear (conj _ _)))).
 - rewrite /RFJointWBResolution.controls Rd eqxx. exact Drop.
 rewrite /RFJointAlternate.fronts Rd eqxx. exact (or_introl Drop).
Qed.
Print Assumptions recover.
End EventReplayPriorBranch.
