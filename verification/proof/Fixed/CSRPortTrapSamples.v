From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel TLBExecution CheckerRows CheckerSnapshot CSRPortData
 CSRPortTransaction CSRPortPlainAccess CSRPortStateBranches CSRPortPlainOther FixedCSRAllowed
 CSRPortTvalEvent CSRPortSyncTrap CSRPortTrapPulse CSRPortModeTime CSRPortModeLogic
 EventPortVector EventPortSources ActualEdgeSnapshot.
From NutFixed Require CSRPortAlignHistory CSRPortIdleControl CSRPortTrapIssued CSRPortFaultTrigger.
From NutFixed Require EventPortCommit.
From NutFixed Require Import CSRPortValueIntent.
Module CSRPortTrapSamples.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortStateBranches.CSRPortStateBranches
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition pins x y :=
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y /\
 (active x 76042%num=false -> active x 75994%num=false -> CSRPortIdleControl.CSRPortIdleControl.vacant x) /\
 (active y 11610%num=true -> CSRPortPlainOther.CSRPortPlainOther.unrelated y ->
   CSRPortAlignHistory.CSRPortAlignHistory.matched y) /\
 (active y 11610%num=true -> active y 19315%num=true ->
    CSRPortFaultTrigger.CSRPortFaultTrigger.compatible x y (cause (physical y))) /\
 (active y 11610%num=true -> active y 19315%num=false -> ss y=true ->
    nth false (Store.acc 76599%num x) 17=false) /\
 (forall f, fetched f y -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false ->
    active y 19315%num=false).
Definition external (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=pins x y.
Definition fields x y :=
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y /\
 (active x 76042%num=false -> active x 75994%num=false -> CSRPortIdleControl.CSRPortIdleControl.vacant x \/ CSRPortValueInstructions.replayed x) /\
 (active y 11610%num=true -> CSRPortPlainOther.CSRPortPlainOther.unrelated y ->
   CSRPortAlignHistory.CSRPortAlignHistory.matched y) /\
 (active y 11610%num=true -> active y 19315%num=true ->
    CSRPortSyncTrap.CSRPortSyncTrap.pc x y /\
    CSRPortTvalEvent.CSRPortTvalEvent.agreement x y (cause (physical y))) /\
 (active y 11610%num=true -> active y 19315%num=false -> ss y=true ->
    nth false (Store.acc 76599%num x) 17=false) /\
 (forall f, fetched f y -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false ->
    active y 19315%num=false).
Definition minimal (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=fields x y.
Definition source choices inputs :=
 windows choices inputs (CSRPortTrapIssued.CSRPortTrapIssued.origin choices) /\
 windows choices inputs external.
Theorem checked choices inputs : source choices inputs -> windows choices inputs minimal.
Proof.
 move=> [Line Raw] start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Align [Idle [Even [Fault Rest]]]]:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Align. split.
 - move=> Warm Gap. left. exact (Idle Warm Gap).
 split;first exact Even. split;last exact Rest.
 move=> Live Raised. split.
 - exact (CSRPortTrapIssued.CSRPortTrapIssued.match_pc _ _ Line _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live Raised).
 have On:is_zero (Store.acc 11610%num (lane_store u))=false.
 { unfold active in Live. by move:Live;case:(is_zero _). }
 have Valid:active (lane_store v) 75994%num=true.
 { by rewrite /active (proj2 (EventPortCommit.EventPortCommit.commit_capture v w u On)). }
 have No:=proj1 (proj2 Align Valid).
 exact (CSRPortFaultTrigger.CSRPortFaultTrigger.selected (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)
   (lane_store u) (cause (physical (lane_store u))) No (Fault Live Raised)).
Qed.
Print Assumptions checked.
End CSRPortTrapSamples.
