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
 CSRPortStateCollect CSRPortIRQReady CSRPortLedgerWindow CSRPortSeal CSRPortSealPlain.
Module CSRPortPhysicalTrace.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition source choices inputs :=
 windows choices inputs CSRPortIdleBoundary.CSRPortIdleBoundary.instruction /\
 windows choices inputs CSRPortIdleBoundary.CSRPortIdleBoundary.minimal /\
 CSRPortSyncCollect.CSRPortSyncCollect.source choices inputs /\
 CSRPortStateCollect.CSRPortStateCollect.source choices inputs.
Theorem core choices inputs result rule :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved rule -> source choices inputs ->
 CSRPortBalancedHistory.CSRPortBalancedHistory.covered choices rule inputs.
Proof.
 move=> Run Along Valid [Cmd [Pins [Syn Sta]]].
 have [Mode Raw]:=CSRPortIdleBoundary.CSRPortIdleBoundary.checked choices inputs Cmd Pins.
 have Pulse:=CSRPortModePulse.CSRPortModePulse.controls _ _ _ Run Mode.
 have Effects:=CSRPortEventLedger.CSRPortEventLedger.derive _ _ _ Run Pulse (CSRPortEventRequirements.CSRPortEventRequirements.checked _ _ _ Run Raw).
 have Sync:=CSRPortSyncCollect.CSRPortSyncCollect.gather _ _ _ _ Run Along Valid Syn.
 have State:=CSRPortStateCollect.CSRPortStateCollect.gather _ _ _ _ Run Along Valid Sta.
 apply (CSRPortBalancedHistory.CSRPortBalancedHistory.close _ _ _ _ Run).
 split;first exact Pulse.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Pair Prev.
 have [T S0]:=Effects _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Pair Prev.
 split.
 - exact (Sync _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short (proj1 Pair) Prev T).
 exact (State _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short (proj2 Pair) Prev S0).
Qed.
Theorem rules choices inputs result rule :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved rule -> source choices inputs ->
 CSRPortIRQReady.CSRPortIRQReady.source choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices rule inputs.
Proof.
 move=> Run Along Valid Base IRQ.
 exact (CSRPortBalancedHistory.CSRPortBalancedHistory.addIRQ _ _ _
   (core _ _ _ _ Run Along Valid Base)
   (CSRPortIRQReady.CSRPortIRQReady.gather _ _ _ _ Run Along Valid IRQ)).
Qed.
Definition evidence choices inputs result :=
 exists accept, RFJoint.proved accept /\ CSRPortSeal.CSRPortSeal.history accept choices inputs result /\
 source choices inputs.
Definition irq_history choices inputs result :=
 evidence choices inputs result /\ CSRPortIRQReady.CSRPortIRQReady.source choices inputs.
Definition plain_history choices inputs result :=
 evidence choices inputs result /\ CSRPortLedgerWindow.CSRPortLedgerWindow.source choices inputs.
Lemma existing choices inputs result :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result -> CSRPortSealPlain.CSRPortSealPlain.joint_history choices inputs result.
Proof.
 move=> Run Along [[accept [Valid [Prior Base]]] Extra].
 have Modes:=proj1 (core _ _ _ _ Run Along Valid Base).
 exists accept. split;first exact Valid. split;first exact Prior.
 exact (CSRPortLedgerWindow.CSRPortLedgerWindow.all_steps _ _ _ _ Run Along Valid Modes Extra).
Qed.
Print Assumptions core.
Print Assumptions rules.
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
Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_49_38_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_67_20_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_69_18_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_70_17_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.relaxed choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_76_11_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_76_11_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_75_12_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_75_12_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_74_13_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_74_13_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_73_14_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.addr choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_73_14_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_72_15_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_72_15_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_71_16_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_71_16_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_61_26_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_61_26_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 plain_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_59_28_requests choices inputs result Run Along
    (CSRPortSealPlain.CSRPortSealPlain.config choices inputs result Run Along (existing _ _ _ Run Along History))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_59_28_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_62_25_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_62_25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_62_25_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_62_25_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_60_27_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_60_27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_60_27_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_60_27_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_55_32_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_55_32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_55_32_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_55_32_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_51_36_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_51_36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_51_36_requests choices inputs result Run Along
    (readyTrap choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_51_36_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_54_33_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_54_33_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_54_33_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_50_37_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_50_37_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_50_37_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_58_29_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_58_29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_58_29_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_58_29_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_57_30_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_57_30_requests choices inputs result Run Along
    (readyGuard choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_57_30_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_63_24_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_63_24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_63_24_requests choices inputs result Run Along
    (readyValue choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_63_24_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_56_31_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_56_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsValue.lo_assert_backend_wbu_checker_checker_assert_56_31_requests choices inputs result Run Along
    (readyValue choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_56_31_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_64_23_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_64_23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_64_23_requests choices inputs result Run Along
    (readyStatus choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_64_23_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_48_39_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 evidence choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_48_39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsStatus.lo_assert_backend_wbu_checker_checker_assert_48_39_requests choices inputs result Run Along
    (readyStatus choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_48_39_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_68_19_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_68_19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_68_19_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_68_19_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_43_44_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_43_44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_43_44_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_43_44_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_65_22_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_65_22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_65_22_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_65_22_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_66_21_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_66_21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_66_21_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_66_21_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_53_34_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_53_34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_53_34_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_53_34_physical.
Theorem lo_assert_backend_wbu_checker_checker_assert_52_35_physical : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 irq_history choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_52_35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along History.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_52_35_requests choices inputs result Run Along
    (readyIRQ choices inputs result Run Along History)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_52_35_physical.
End CSRPortPhysicalTrace.
