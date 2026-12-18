From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FetchQueueRingAlgebra.
From NutFixed Require Import FixedNutCoreModel TLBExecution CSRPortPCFIFO CSRPortPCFetchFrontier
 CSRPortPCFetchWalk CSRPortIFUPipeOrder CSRPortIFUControl CSRPortIFULine CSRPortIFUCursor
 CSRPortIFUSequence CSRPortIFULink.
Module CSRPortIFURequests.
Import ActualFlatEdgeView ActualRegisterLane CSRPortPCFIFO.CSRPortPCFIFO
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier CSRPortPCFetchWalk.CSRPortPCFetchWalk
 CSRPortIFUControl.CSRPortIFUControl CSRPortIFULine.CSRPortIFULine CSRPortIFUCursor.CSRPortIFUCursor
 CSRPortIFUSequence.CSRPortIFUSequence CSRPortIFUPipeOrder.CSRPortIFUPipeOrder.
Fixpoint requests (past:seq Store.t):seq (bits*bits) :=
 if past is x::older then
 if cold x || clear x then [::] else tick _ (requests older) (deq x) (issued x) (line x)
 else [::].
Fixpoint address (past:seq Store.t):bits:=
 if past is x::older then
 if cold x then boot else if clear x then fit (Store.acc 8561%num x)
 else if deq x then Store.acc 81779%num x else address older
 else zeros 39.
Definition ordered past:=CSRPortIFULink.CSRPortIFULink.linked _ (address past) (requests past) (cursor past).
Definition fifo past:=map payload (pending past).
Definition input x:=(Store.acc 81781%num x,Store.acc 81779%num x).
Definition present x past:=exists tail,requests past=input x::tail.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Lemma pop_live past:represented past x -> deq x=true -> entering x=true.
Proof.
 move=> [h [t [b [Pos _]]]].
 have [E [_ [D _]]]:= controls v h t b Pos.
 rewrite E D /FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue.
 by case:(ready x).
Qed.
Lemma position_live past:represented past x -> entering x=true ->
 exists tail,fifo past=input x::tail.
Proof.
 move=> Rep Live. have [old [rest [Found Both]]]:=read v _ Rep Live.
 exists (map payload rest). by rewrite /fifo Found /input Both.
Qed.
Lemma kept past:
 current x=cursor past -> ordered past ->
 (deq x=true ->present x past) -> ordered (x::past).
Proof.
 move=> Start Prior Read.
 rewrite /ordered /=. case:(cold x);first reflexivity. case:(clear x);first reflexivity.
 rewrite (record v) Start.
 exact (CSRPortIFULink.CSRPortIFULink.shift _ _ _ _ _ _ _ _ _ Prior Read).
Qed.
End Edge.
Lemma front x past:ordered past ->present x past ->address past=Store.acc 81781%num x.
Proof. rewrite /ordered. move=> L [tail E]. rewrite E in L. exact (proj1 L). Qed.
Print Assumptions kept.
End CSRPortIFURequests.
