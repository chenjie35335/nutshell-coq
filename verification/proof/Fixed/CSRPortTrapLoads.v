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
From NutFixed Require LSUIdleHistory.
Module CSRPortTrapLoads.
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
 (active x 76042%num=false -> active x 75994%num=false -> Store.acc 4300%num x=[::false] /\ Store.acc 4302%num x=[::false]) /\
 (active y 11610%num=true -> CSRPortPlainOther.CSRPortPlainOther.unrelated y ->
   CSRPortAlignHistory.CSRPortAlignHistory.matched y) /\
 (active y 11610%num=true -> active y 19315%num=true ->
    CSRPortFaultTrigger.CSRPortFaultTrigger.compatible x y (cause (physical y))) /\
 (active y 11610%num=true -> active y 19315%num=false -> ss y=true ->
    nth false (Store.acc 76599%num x) 17=false) /\
 (forall f, fetched f y -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false ->
    active y 19315%num=false).
Definition pending (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=fields x y.
Definition source choices inputs :=
 windows choices inputs (CSRPortTrapIssued.CSRPortTrapIssued.origin choices) /\
 windows choices inputs pending.
Theorem checked choices inputs :
 lo_assumptions_along choices inputs -> source choices inputs ->
 windows choices inputs (CSRPortTrapIssued.CSRPortTrapIssued.origin choices) /\ windows choices inputs external.
Proof.
 move=> Along [Line Raw]. split;first exact Line.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Align [Page Rest]]:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Align. split;last exact Rest.
 move=> Warm Off. have [L S0]:=Page Warm Off.
 split;first exact L. split;first exact S0.
 have [_ Idle]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs _ _ _ _ v Init Along Split Trace.
 move=> Bad. by rewrite /active Idle in Bad.
Qed.
Print Assumptions checked.
End CSRPortTrapLoads.
