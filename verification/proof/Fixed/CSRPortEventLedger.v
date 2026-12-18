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
From NutFixed Require Import CSRPortSyncInput CSRPortSyncTrap CSRPortSyncControl CSRPortStateControl CSRPortEventCold
 CSRPortTrapHistory CSRPortEventSignal CSRPortTrapPulse CSRPortBalance CSRPortModeTime CSRPortModeLogic
 EventPortVector EventPortSources ActualEdgeSnapshot.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CSRPortValueIntent.
Module CSRPortEventLedger.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortStateBranches.CSRPortStateBranches CSRPortStatePair.CSRPortStatePair
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma legal y f : selected y -> size (Store.acc 19671%num y) = 12 ->
 denied y=false -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false.
Proof.
 move=> [n [In Hit]] Len Ok.
 have Addr:=selected_address y n Len Hit.
 have /andP[Member Open]:=proj1 (CSRPortStatePair.CSRPortStatePair.supported n In).
 rewrite /FixedCSRAllowed.FixedCSRAllowed.invalid /FixedCSRAllowed.FixedCSRAllowed.absent
 /FixedCSRAllowed.FixedCSRAllowed.protected Addr Member (negbTE Open).
 rewrite andFb !orbF. exact Ok.
Qed.
Definition boundary x y :=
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
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=boundary x y.
Definition confirmed (_:C.circuit_state) (_:seq C.sample) s0 s1 (_:C.circuit_state) x y :=
 CSRPortBalance.CSRPortBalance.pair s0 s1 -> CSRPortBalance.CSRPortBalance.mode x y ->
 CSRPortSyncControl.CSRPortSyncControl.control x y /\
 CSRPortStateControl.CSRPortStateControl.control x y.
Theorem derive choices inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs CSRPortBalance.CSRPortBalance.pulse ->
 windows choices inputs source -> windows choices inputs confirmed.
Proof.
 move=> Run Pulse Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Pair Mode.
 pose x:=lane_store v. pose y:=lane_store u.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have [Align [ValueClear [Aligned [Faulted [Saved Normal]]]]]:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Prior:=Pulse _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have [Warm [Idle [Unique [Trap Decision]]]]:=CSRPortEventCold.CSRPortEventCold.actual
    _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have [Active NoIRQ]:=Trap Align.
 have XL:=CSRPortTrapHistory.CSRPortTrapHistory.actual _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Current (Live:active y 11610%num=true) : links x y :=Prior (Warm Live) (Mode Live) Pair.
 have Raised (Live:active y 11610%num=true) (Fault:active y 19315%num=true):
   CSRPortSyncInput.CSRPortSyncInput.source x y :=
   CSRPortEventSignal.CSRPortEventSignal.sync x y Live Fault Align (NoIRQ Live)
     Decision (Current Live) (XL Live Fault) (proj1 (Faulted Live Fault)).
 change (CSRPortSyncControl.CSRPortSyncControl.control x y /\ CSRPortStateControl.CSRPortStateControl.control x y).
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Active.
 split.
 - split.
   + case Live:(active y 11610%num).
     * case Fault:(active y 19315%num).
       -- right. exact (conj (Warm Live) (conj Live (Raised Live Fault))).
       left. split;first by rewrite Active Fault andbF.
       exact (fun _=>Fault).
     left. split;first by rewrite Active Live.
     move=> On. by rewrite Live in On.
   move=> f Fetch Allowed. have Good:active y 19315%num=false:=Normal f Fetch Allowed.
   split;first by rewrite Active Good andbF.
   exact (fun _=>Good).
 split.
 - move=> Off Reset. have Low:active x 77895%num=false by rewrite Active Off.
   split;first exact Low. split;first exact (Idle Off Reset).
   case:(ValueClear Reset Low)=>[Clear|[_ Replay]];[by left|by right].
 split.
 - move=> Live. split;first exact (Aligned Live).
   split.
   + move=> Fault. split.
     * exact (CSRPortEventSignal.CSRPortEventSignal.status x y (Warm Live) Live Fault (Current Live) (Mode Live)).
     exact (conj (CSRPortSyncInput.CSRPortSyncInput.fields x y (Raised Live Fault)) (proj2 (Faulted Live Fault))).
   move=> Good. have Low:active x 77895%num=false by rewrite Active Good andbF.
   split;first exact (Warm Live).
   split;first exact Low.
   split.
   { case:(ValueClear (Warm Live) Low)=>[Clear|[Off _]];first exact Clear.
     by rewrite Live in Off. }
   split;first exact (fun _=>CSRPortEventSignal.CSRPortEventSignal.returning x y Live Good (Current Live) Unique (Saved Live Good)).
   exact (fun f Fetch=>CSRPortEventSignal.CSRPortEventSignal.regular SU x f Fetch Good (Current Live)).
 move=> f Fetch Selected Allowed.
 exact (Normal f Fetch (legal y f Selected (proj2 (FixedCSRGuards.FixedCSRGuards.address SU)) Allowed)).
Qed.
Print Assumptions derive.
End CSRPortEventLedger.
