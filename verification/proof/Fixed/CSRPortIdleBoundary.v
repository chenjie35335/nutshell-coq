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
From NutFixed Require CSRPortAlignHistory CSRPortIdleControl CSRPortModePulse.
From NutFixed Require Import CSRPortValueIntent.
Module CSRPortIdleBoundary.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortStateBranches.CSRPortStateBranches
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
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
Definition instruction (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 active x 76042%num=false ->
 (active y 11610%num=true -> active y 19315%num=false ->
  (CSRPortPlainOther.CSRPortPlainOther.unrelated y \/ Store.acc 8366%num x=zeros 7) ->
  CSRPortModePulse.CSRPortModePulse.instruction x y).
Theorem checked choices inputs :
 windows choices inputs instruction -> windows choices inputs minimal ->
 windows choices inputs CSRPortModePulse.CSRPortModePulse.source /\ windows choices inputs source.
Proof.
 move=> Inst Raw. split.
 - move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Warm.
   exact (conj (proj1 (Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB))
      (Inst _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Warm)).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Align [Idle Tail]]:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Align. split;last exact Tail.
 move=> Warm Gap. case:(Idle Warm Gap)=>[Vacant|Replay];last by right.
 left. exact (CSRPortIdleControl.CSRPortIdleControl.clear
   (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) Gap Vacant).
Qed.
Print Assumptions checked.
End CSRPortIdleBoundary.
