From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot ForwardNodes EventPortSignals EventPortDelay
 CSRPortPCPattern CSRPortPCSlot CSRPortPCSubstitute CSRPortPCDestination.
Module CSRPortPCWordValid.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortPCPattern.CSRPortPCPattern.
Definition lit i word:=(padded (value_bits i)==low 32 (andB word (padded (test_bits i)))).
Lemma omit i:lit i (from_nat 32 19)=false /\ lit i (zeros 32)=false.
Proof. destruct i;split;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem active: is_zero (Store.acc 11610%num z)=false ->
 CSRPortPCDestination.CSRPortPCDestination.route z=CSRPortPCDestination.CSRPortPCDestination.Offset ->
 is_zero (Store.acc 75730%num z)=false /\ Store.acc 8408%num x<>zeros 64.
Proof.
 move=> Live Offset.
 have Snap:=ActualEdgeSnapshot.snap u.
 have [i Row]:=CSRPortPCSlot.CSRPortPCSlot.actual Snap Offset.
 have H:=CSRPortPCSlot.CSRPortPCSlot.hit_row _ _ Row.
 have Hit:lit i (Store.acc 19145%num z)=true.
 { unfold ForwardNodes.CSRRead.enabled in H. rewrite (compare Snap i) in H.
   change (~~is_zero [::lit i (Store.acc 19145%num z)]=true) in H.
   by case:(lit i (Store.acc 19145%num z)) in H |- *. }
 have Normal:is_zero (Store.acc 75730%num z)=false.
 { case E:(is_zero (Store.acc 75730%num z));last reflexivity.
   have N:Store.acc 19145%num z=from_nat 32 19:=CSRPortPCSubstitute.CSRPortPCSubstitute.substituted Snap Live E.
   by rewrite N (proj1 (omit i)) in Hit. }
 split;first exact Normal.
 move=> Empty.
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have Clock:=proj2 (EventPortDelay.EventPortDelay.instruction v w u Fire).
 have Ref:=EventPortSignals.EventPortSignals.instruction Snap Live Normal.
 have Zero:Store.acc 19145%num z=zeros 32.
 { unfold lane_store in Clock,Empty |- *. by rewrite Ref Clock Empty. }
 by rewrite Zero (proj2 (omit i)) in Hit.
Qed.
End Edges.
Print Assumptions active.
End CSRPortPCWordValid.
