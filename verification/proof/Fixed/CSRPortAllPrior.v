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
Module CSRPortAllPrior.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortHistoryUpdate.CSRPortHistoryUpdate CSRPortModeTime.CSRPortModeTime
 CSRPortHistoryPairs.CSRPortHistoryPairs RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition rules choices rule inputs :=
 windows choices inputs (needSync choices rule) /\
 windows choices inputs (needIRQ choices rule) /\
 windows choices inputs (needState choices rule).
Theorem live choices rule inputs result (r:CSRPortPhysical.CSRPortPhysical.cell) start (xs:seq C.sample) i0 i1 rest older s0 s1 stores :
 generated_lo_run choices inputs=Some result ->
 rules choices rule inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i0::i1::rest) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 logged choices start (rcons (rcons xs i0) i1) s1 stores ->
 RFJointCycle.all_before rule stores ->
 CSRPortStored.CSRPortStored.prior r (F.Cycle (size xs).+1) (Some s0) s1.
Proof.
 move=> Run [Sync [IRQ State]] Init Split Trace EX Mid Log Earlier.
 have LIRQ:=CSRPortGroupPrefix.CSRPortGroupPrefix.live_prefix RequestsIRQ.issue invIRQ
   ActiveIRQ.silence nextIRQ choices rule inputs result start xs i0 i1 rest older s0 s1 stores Run
   (CSRPortGroupClose.CSRPortGroupClose.lift RequestsIRQ.issue invIRQ choices rule inputs IRQ)
    Init Split Trace EX Mid Log Earlier.
 have LSync:=CSRPortGroupPrefix.CSRPortGroupPrefix.live_prefix issueSync invSync
   idleSync nextSync choices rule inputs result start xs i0 i1 rest older s0 s1 stores Run
   (CSRPortGroupClose.CSRPortGroupClose.lift issueSync invSync choices rule inputs Sync)
    Init Split Trace EX Mid Log Earlier.
 have LState:=CSRPortGroupPrefix.CSRPortGroupPrefix.live_prefix issueState invState
   idleState nextState choices rule inputs result start xs i0 i1 rest older s0 s1 stores Run
   (CSRPortGroupClose.CSRPortGroupClose.lift issueState invState choices rule inputs State)
    Init Split Trace EX Mid Log Earlier.
 destruct r.
 - exact (proj1 LIRQ).
 - exact (proj1 LIRQ).
 - exact (proj1 LIRQ).
 - exact (proj1 LIRQ).
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj1 LState)).
 - exact (proj1 (proj2 LState)).
 - exact (proj1 (proj2 LState)).
Qed.
Print Assumptions live.
End CSRPortAllPrior.
