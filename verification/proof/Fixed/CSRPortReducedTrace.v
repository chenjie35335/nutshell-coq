From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortResetRun CSRPortResetLift CSRPortRequestsTrap CSRPortRequestsState
 CSRPortActiveTrap CSRPortActiveState CSRPortTrap CSRPortGuard CSRPortIRQ CSRPortValue CSRPortStatus
 CSRPortTrapEdges CSRPortGuardEdges CSRPortIRQTrace CSRPortValueTrace CSRPortStatusTrace CSRPortStatusShape
 CSRPortTrapSources CSRPortGuardSources CSRPortIRQMasks CSRPortValueMasks CSRPortStatusMasks.
From NutFixed Require Import CSRPortHistoryUpdate CSRPortActivity CSRPortModeTime CSRPortPrefixWalk CSRPortGroupClose.
From NutFixed Require Import RFPortObservation RFPortJoint RFPortJointCycle
 CSRPortHistoryPairs CSRPortPhysical CSRPortStored CSRPortGroupPrefix.
From NutFixed Require Import CSRPortAllPrior CSRPortBalance CSRPortPrefixWalk.
From NutFixed Require CSRPortLedger.
From NutFixed Require Import CSRPortRequestsPlain.
From NutFixed Require CSRPortBalancedHistory CSRPortIdleBoundary CSRPortEventRequirements CSRPortEventLedger CSRPortModePulse CSRPortSyncCollect
 CSRPortDecodedState CSRPortDecodedIRQ CSRPortDecodedPlain CSRPortSeal CSRPortSealPlain.
From NutFixed Require Import CSRPortData CSRPortTransaction CSRPortPlainAccess CSRPortModeLogic
 EventPortVector EventPortSources FixedCSRAllowed.
From NutFixed Require CSRPortTrapPulse CSRPortTrapIssued CSRPortTrapSamples CSRPortTrapLoads
 CSRPortFaultTrigger CSRPortBranchHistory CSRPortDecodedSync CSRPortHistoryCriteria CSRPortSyncCells.
From NutFixed Require CSRPortEventRequests CSRPortEventOwnership CSRPortStatePair CSRPortStatePhysical
 CSRPortIRQSlot CSRPortIRQSource CSRPortSelectors CSRPortOpcode CSRPortNoForeign.
From NutFixed Require CSRPortCommandWindow CSRPortPCPins CSRPortPCResolvedViews.
From NutFixed Require Import CSRPortFetchGrant.
From NutFixed Require Import CSRPortValueIntent.
Module CSRPortReducedTrace.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Source.
Variable selected:Store.t->Prop.
Variable supported:Store.t->Store.t->CSRPortOpcode.CSRPortOpcode.form->Prop.
Definition writes choices inputs:=
 windows choices inputs (fun start path _ _ final x y=>
  forall f,fetched f y -> selected y -> denied y=false ->
  supported x y f).
Lemma offer choices inputs:
 windows choices inputs CSRPortEventOwnership.CSRPortEventOwnership.active_form ->
 writes choices inputs ->
 CSRPortDecodedSync.CSRPortDecodedSync.direct selected (fun _ _=>True) supported choices inputs.
Proof.
 move=> Decode Policy start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Fetch Form]:=Decode _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Ready:=Policy _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Fetch. split;first exact Logic.I.
 move=> f Fetched Sel. split.
 - move=> _ _. rewrite (Form f Fetched). destruct f;vm_compute;discriminate.
 move=> _ Permit. split.
 - exact (CSRPortFetchGrant.CSRPortFetchGrant.actual u _ _ _ _ _ Init Fetched).
 exact (Ready f Fetched Sel Permit).
Qed.
End Source.
Definition sync_writes:=writes CSRPortSyncCells.CSRPortSyncCells.selected CSRPortDecodedSync.CSRPortDecodedSync.limits_only.
Definition state_writes:=writes CSRPortStatePair.CSRPortStatePair.selected CSRPortStatePhysical.CSRPortStatePhysical.restriction.
Definition irq_writes:=writes CSRPortIRQSlot.CSRPortIRQSlot.selected CSRPortIRQSource.CSRPortIRQSource.condition.
Definition plain_writes:=writes CSRPortSelectors.CSRPortSelectors.selected (fun _ _ _=>True).
Definition fields x y :=
 (active x 76042%num=false -> active x 75994%num=false ->
   (Store.acc 4300%num x=[::false] /\ Store.acc 4302%num x=[::false]) \/
   CSRPortValueInstructions.replayed x) /\
 (active y 11610%num=true -> active y 19315%num=true ->
    CSRPortFaultTrigger.CSRPortFaultTrigger.compatible x y (cause (physical y))) /\
 (active y 11610%num=true -> active y 19315%num=false -> ss y=true ->
    nth false (Store.acc 76599%num x) 17=false).
Definition pending (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=fields x y.
Definition source choices inputs :=
 windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices) /\
 windows choices inputs CSRPortBranchHistory.CSRPortBranchHistory.source /\
 windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices) /\
 windows choices inputs pending /\
 sync_writes choices inputs /\ state_writes choices inputs.
Lemma decoder choices inputs: source choices inputs ->
 windows choices inputs CSRPortEventOwnership.CSRPortEventOwnership.active_form.
Proof.
 move=> [_ [_ [Conditions _]]].
 exact (CSRPortEventOwnership.CSRPortEventOwnership.derive _ _ Conditions).
Qed.
(* Keep the per-window response and pulse available to a strict-prefix
   caller that needs the final privilege transition on a shorter log. *)
Theorem baseline choices inputs result rule :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved rule -> source choices inputs ->
 CSRPortBalancedHistory.CSRPortBalancedHistory.baseline choices rule inputs.
Proof.
 move=> Run Along Valid Base.
 have Decode:=decoder _ _ Base.
 have [Origin [Returns [Packets [Fields [Syn Sta]]]]]:=Base.
 have Issued:=CSRPortCommandWindow.CSRPortCommandWindow.derive _ _ Packets.
 have Cmd:windows choices inputs CSRPortIdleBoundary.CSRPortIdleBoundary.instruction.
 { move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Warm Live Low _.
   exact (Issued _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live Low). }
 have Aligned:=CSRPortEventRequests.CSRPortEventRequests.derive _ _ Packets.
 have [Events Branch]:=CSRPortBranchHistory.CSRPortBranchHistory.derive _ _ _ Run Returns.
 have Inputs:CSRPortPCPins.CSRPortPCPins.source choices inputs.
 { split;first exact Origin.
   move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   have Align:=Aligned _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
   have [Idle Rest]:=Fields _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
   split;first exact Align. split;first exact Idle. split;last exact Rest.
   move=> Live Ignored.
   exact (Branch _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live). }
 have Pins:=CSRPortPCPins.CSRPortPCPins.checked _ _ Along Inputs.
 have [Mode Raw]:=CSRPortIdleBoundary.CSRPortIdleBoundary.checked choices inputs Cmd Pins.
 have Pulse:=CSRPortModePulse.CSRPortModePulse.controls _ _ _ Run Mode.
 have Effects:=CSRPortEventLedger.CSRPortEventLedger.derive _ _ _ Run Pulse (CSRPortEventRequirements.CSRPortEventRequirements.checked _ _ _ Run Raw).
 have Sync:=CSRPortDecodedSync.CSRPortDecodedSync.gather _ _ _ _ Run Along Valid (conj Events (offer _ _ _ _ Decode Syn)).
 have State:=CSRPortDecodedState.CSRPortDecodedState.gather _ _ _ _ Run Along Valid (offer _ _ _ _ Decode Sta).
 split;first exact Pulse.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Pair Prev.
 have [T S0]:=Effects _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Pair Prev.
 split.
 - exact (Sync _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short (proj1 Pair) Prev T).
 exact (State _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short (proj2 Pair) Prev S0).
Qed.
Theorem core choices inputs result rule :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved rule -> source choices inputs ->
 CSRPortBalancedHistory.CSRPortBalancedHistory.covered choices rule inputs.
Proof.
 move=> Run Along Valid Base.
 exact (CSRPortBalancedHistory.CSRPortBalancedHistory.close _ _ _ _ Run
   (baseline _ _ _ _ Run Along Valid Base)).
Qed.
Theorem rules choices inputs result rule :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved rule -> source choices inputs ->
 irq_writes choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices rule inputs.
Proof.
 move=> Run Along Valid Base IRQ.
 exact (CSRPortBalancedHistory.CSRPortBalancedHistory.addIRQ _ _ _
   (core _ _ _ _ Run Along Valid Base)
   (CSRPortDecodedIRQ.CSRPortDecodedIRQ.gather _ _ _ _ Run Along Valid (offer _ _ _ _ (decoder _ _ Base) IRQ))).
Qed.
Definition evidence choices inputs result :=
 exists accept, RFJoint.proved accept /\ CSRPortSeal.CSRPortSeal.history accept choices inputs result /\
 source choices inputs.
Definition irq_history choices inputs result :=
 evidence choices inputs result /\ irq_writes choices inputs.
Definition plain_history choices inputs result :=
 evidence choices inputs result.
Lemma plain_unrestricted choices inputs : plain_writes choices inputs.
Proof.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 move=> f Fetch Sel Permit. exact Logic.I.
Qed.
Lemma existing choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result -> CSRPortSealPlain.CSRPortSealPlain.joint_history choices inputs result.
Proof.
 move=> Run Along [accept [Valid [Prior Base]]].
 have Extra:=plain_unrestricted choices inputs.
 have Modes:=proj1 (core _ _ _ _ Run Along Valid Base).
 exists accept. split;first exact Valid. split;first exact Prior.
 exact (CSRPortDecodedPlain.CSRPortDecodedPlain.all_steps _ _ _ _ Run Along Valid Modes (offer _ _ _ _ (decoder _ _ Base) Extra)).
Qed.
Lemma readyTrap choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result -> RequestsTrap.request_protocol choices inputs.
Proof.
 move=> Run Along [accept [Valid [Prior Base]]].
 have Cover:=core _ _ _ _ Run Along Valid Base.
 exact (CSRPortSeal.CSRPortSeal.readyTrap _ _ _ _ Run Valid Prior (proj1 (proj2 Cover))).
Qed.
Lemma readyGuard choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result -> RequestsGuard.request_protocol choices inputs.
Proof.
 move=> Run Along [accept [Valid [Prior Base]]].
 have Cover:=core _ _ _ _ Run Along Valid Base.
 exact (CSRPortSeal.CSRPortSeal.readyGuard _ _ _ _ Run Valid Prior (proj1 (proj2 Cover))).
Qed.
Lemma readyStatus choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result -> RequestsStatus.request_protocol choices inputs.
Proof.
 move=> Run Along [accept [Valid [Prior Base]]].
 have Cover:=core _ _ _ _ Run Along Valid Base.
 exact (CSRPortSeal.CSRPortSeal.readyStatus _ _ _ _ Run Valid Prior (proj2 (proj2 Cover))).
Qed.
Lemma readyValue choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result -> RequestsValue.request_protocol choices inputs.
Proof.
 move=> Run Along [accept [Valid [Prior Base]]].
 have Cover:=core _ _ _ _ Run Along Valid Base.
 exact (CSRPortSeal.CSRPortSeal.readyValue _ _ _ _ Run Valid Prior (proj2 (proj2 Cover))).
Qed.
Lemma readyIRQ choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result -> RequestsIRQ.request_protocol choices inputs.
Proof.
 move=> Run Along [[accept [Valid [Prior Base]]] Extra].
 have Cover:=rules _ _ _ _ Run Along Valid Base Extra.
 exact (CSRPortSeal.CSRPortSeal.readyIRQ _ _ _ _ Run Valid Prior (proj1 (proj2 Cover))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_49_38_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_67_20_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_69_18_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_70_17_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_76_11_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_75_12_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_74_13_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_73_14_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_72_15_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_71_16_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_61_26_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_59_28_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_62_25_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_62_25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_62_25_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_60_27_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_60_27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_60_27_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_55_32_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_55_32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_55_32_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_51_36_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_51_36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_51_36_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_54_33_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_54_33_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_50_37_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_50_37_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_58_29_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_58_29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_58_29_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_57_30_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_57_30_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_63_24_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_63_24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_63_24_requests choices inputs result Run Along
    (readyValue choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_56_31_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_56_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_56_31_requests choices inputs result Run Along
    (readyValue choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_64_23_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_64_23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_64_23_requests choices inputs result Run Along
    (readyStatus choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_48_39_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_48_39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_48_39_requests choices inputs result Run Along
    (readyStatus choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_68_19_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_68_19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_68_19_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_43_44_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_43_44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_43_44_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_65_22_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_65_22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_65_22_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_66_21_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_66_21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_66_21_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_53_34_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_53_34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_53_34_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_52_35_reduced : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_52_35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_52_35_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
(* One shared traversal audits every endpoint below; all original proofs are unchanged. *)
Definition reduced_endpoints_assumption_audit := (@baseline, (@core, (@rules, (@lo_assert_backend_wbu_checker_checker_assert_49_38_reduced, (@lo_assert_backend_wbu_checker_checker_assert_67_20_reduced, (@lo_assert_backend_wbu_checker_checker_assert_69_18_reduced, (@lo_assert_backend_wbu_checker_checker_assert_70_17_reduced, (@lo_assert_backend_wbu_checker_checker_assert_76_11_reduced, (@lo_assert_backend_wbu_checker_checker_assert_75_12_reduced, (@lo_assert_backend_wbu_checker_checker_assert_74_13_reduced, (@lo_assert_backend_wbu_checker_checker_assert_73_14_reduced, (@lo_assert_backend_wbu_checker_checker_assert_72_15_reduced, (@lo_assert_backend_wbu_checker_checker_assert_71_16_reduced, (@lo_assert_backend_wbu_checker_checker_assert_61_26_reduced, (@lo_assert_backend_wbu_checker_checker_assert_59_28_reduced, (@lo_assert_backend_wbu_checker_checker_assert_62_25_reduced, (@lo_assert_backend_wbu_checker_checker_assert_60_27_reduced, (@lo_assert_backend_wbu_checker_checker_assert_55_32_reduced, (@lo_assert_backend_wbu_checker_checker_assert_51_36_reduced, (@lo_assert_backend_wbu_checker_checker_assert_54_33_reduced, (@lo_assert_backend_wbu_checker_checker_assert_50_37_reduced, (@lo_assert_backend_wbu_checker_checker_assert_58_29_reduced, (@lo_assert_backend_wbu_checker_checker_assert_57_30_reduced, (@lo_assert_backend_wbu_checker_checker_assert_63_24_reduced, (@lo_assert_backend_wbu_checker_checker_assert_56_31_reduced, (@lo_assert_backend_wbu_checker_checker_assert_64_23_reduced, (@lo_assert_backend_wbu_checker_checker_assert_48_39_reduced, (@lo_assert_backend_wbu_checker_checker_assert_68_19_reduced, (@lo_assert_backend_wbu_checker_checker_assert_43_44_reduced, (@lo_assert_backend_wbu_checker_checker_assert_65_22_reduced, (@lo_assert_backend_wbu_checker_checker_assert_66_21_reduced, (@lo_assert_backend_wbu_checker_checker_assert_53_34_reduced, @lo_assert_backend_wbu_checker_checker_assert_52_35_reduced)))))))))))))))))))))))))))))))).
Print Assumptions reduced_endpoints_assumption_audit.
End CSRPortReducedTrace.
