From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortTransaction CSRPortALU CSRPortOpcode CSRPortPlainFrame CSRPortPlainAccess CSRPortPlainEnable
 CSRPortWritePolicy CSRPortPlainMatch CSRPortIRQRoute CSRPortPermission CSRPortSelectors
 CSRPortIssueEnable CSRPortPrivCheck CSRPortInvalidForms CSRPortSilent FixedCSRAllowed.
From NutFixed Require Import CSRPortSoftware CSRPortStateBranches CSRPortStatusPolicy
 CSRPortRequestsState FixedCSRGuards CSRPortLegalBits CSRPortIRQPolicy.
From NutFixed Require Import CSRPortStatePair CSRPortStateFault CSRPortTvalPrior CSRPortTvalCombined
 CSRPortTvalEvent CSRPortStatusEvent CSRPortSyncEvents CSRPortPlainOther.
From NutFixed Require Import CSRPortSyncInput CSRPortSyncTrap CSRPortSyncControl CSRPortEventCold
 CSRPortTrapHistory CSRPortEventSignal CSRPortTrapPulse CSRPortBalance CSRPortModeTime CSRPortModeLogic
 EventPortVector EventPortSources ActualEdgeSnapshot.
From NutFixed Require Import TLBExecution.
From NutFixed Require CSRPortAlignHistory CSRPortFaultSilent.
From NutFixed Require Import CSRPortValueIntent EventPortCommit.
Module CSRPortEventRequirements.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortStateBranches.CSRPortStateBranches CSRPortStatePair.CSRPortStatePair
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition boundary x y :=
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y /\
 (active x 76042%num=false -> active x 75994%num=false -> Value.clear x \/ CSRPortValueInstructions.replayed x) /\
 (active y 11610%num=true -> CSRPortPlainOther.CSRPortPlainOther.unrelated y ->
   CSRPortAlignHistory.CSRPortAlignHistory.matched y) /\
 (active y 11610%num=true -> active y 19315%num=true ->
    CSRPortSyncTrap.CSRPortSyncTrap.pc x y /\
    CSRPortTvalEvent.CSRPortTvalEvent.agreement x y (cause (physical y))) /\
 (active y 11610%num=true -> active y 19315%num=false -> ss y=true ->
    nth false (Store.acc 76599%num x) 17=false) /\
 (forall f, fetched f y -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false ->
    active y 19315%num=false).
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=boundary x y.
Definition full_boundary x y :=
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y /\
 (active x 76042%num=false -> active x 77895%num=false ->
   Value.clear x \/ (active y 11610%num=false /\ CSRPortValueInstructions.replayed x)) /\
 (active y 11610%num=true -> CSRPortPlainOther.CSRPortPlainOther.unrelated y ->
   CSRPortTvalPrior.CSRPortTvalPrior.aligned y) /\
 (active y 11610%num=true -> active y 19315%num=true ->
    CSRPortSyncTrap.CSRPortSyncTrap.pc x y /\
    CSRPortTvalEvent.CSRPortTvalEvent.agreement x y (cause (physical y))) /\
 (active y 11610%num=true -> active y 19315%num=false -> ss y=true ->
    nth false (Store.acc 76599%num x) 17=false) /\
 (forall f, fetched f y -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false ->
    active y 19315%num=false).
Definition full_source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=full_boundary x y.
Theorem checked choices inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs source ->
 windows choices inputs full_source.
Proof.
 move=> Run Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Align [Idle [Even Remaining]]]:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Match:=CSRPortAlignHistory.CSRPortAlignHistory.actual _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Align.
 split.
 - move=> Warm Quiet. case Valid:(active (lane_store v) 75994%num).
   + left. exact (CSRPortFaultSilent.CSRPortFaultSilent.normal (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) Valid Quiet).
   + case:(Idle Warm Valid)=>[Clear|Replay];first by left.
     right. split;last exact Replay.
     unfold active. case E:(is_zero (Store.acc 11610%num (lane_store u)));first reflexivity.
     have V:=proj2 (EventPortCommit.EventPortCommit.commit_capture v w u E).
     by rewrite /active V in Valid.
 split;last exact Remaining.
 move=> Live Other. exact (Match (Even Live Other)).
Qed.
Print Assumptions checked.
End CSRPortEventRequirements.
