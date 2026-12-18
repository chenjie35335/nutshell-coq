From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCacheTypes CSRPortIFUCacheStateBits CSRPortIFUCacheFlushBits CSRPortIFUCacheResponseCone.
From NutFixed Require Import CSRPortIFUCacheMarkTypes CSRPortIFUCacheOutput CSRPortIFUCacheFlush
 CSRPortIFUCacheSeen CSRPortIFUCacheDone.
Module CSRPortIFUCacheFacts.
Import ActualFlatEdgeView ActualRegisterLane.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Let wt:=CSRPortIFUCacheMarkTypes.CSRPortIFUCacheMarkTypes.widths (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
Lemma output (f a b c:bool) :
 Store.acc 5591%num x=[::a;b;c] ->
 Store.acc 5587%num x=[::f] ->
 Store.acc 5597%num x=[::~~(a || b || c)] /\
 Store.acc 5596%num x=[::a && ~~b && c && ~~f].
Proof.
 move=> H5591 H5587.
 have Front:V.frontier_facts (view_types v) x (CSRPortIFUCacheOutput.CSRPortIFUCacheOutput.frontier f a b c).
 { unfold V.frontier_facts,CSRPortIFUCacheOutput.CSRPortIFUCacheOutput.frontier.
   constructor; first exact (conj (wt 5591%num 3 ltac:(vm_compute;reflexivity)) H5591).
   constructor; first exact (conj (wt 5587%num 1 ltac:(vm_compute;reflexivity)) H5587).
   constructor. }
 split.
 exact (proj2 (CSRPortIFUCacheOutput.CSRPortIFUCacheOutput.control_value v f a b c 5597%num (Fuint 1) [::~~(a || b || c)] Front ltac:(unfold CSRPortIFUCacheOutput.CSRPortIFUCacheOutput.targets; left;reflexivity))).
 exact (proj2 (CSRPortIFUCacheOutput.CSRPortIFUCacheOutput.control_value v f a b c 5596%num (Fuint 1) [::a && ~~b && c && ~~f] Front ltac:(unfold CSRPortIFUCacheOutput.CSRPortIFUCacheOutput.targets; right; left;reflexivity))).
Qed.
Lemma flush (d f a b c:bool) :
 Store.acc 5591%num x=[::a;b;c] ->
 Store.acc 5587%num x=[::f] ->
 Store.acc 140%num x=[::d;d] ->
 Store.acc 5586%num x=[::(a || b || c) && (d || f)].
Proof.
 move=> H5591 H5587 H140.
 have Front:V.frontier_facts (view_types v) x (CSRPortIFUCacheFlush.CSRPortIFUCacheFlush.frontier d f a b c).
 { unfold V.frontier_facts,CSRPortIFUCacheFlush.CSRPortIFUCacheFlush.frontier.
   constructor; first exact (conj (wt 5591%num 3 ltac:(vm_compute;reflexivity)) H5591).
   constructor; first exact (conj (wt 5587%num 1 ltac:(vm_compute;reflexivity)) H5587).
   constructor; first exact (conj (wt 140%num 2 ltac:(vm_compute;reflexivity)) H140).
   constructor. }
 exact (proj2 (CSRPortIFUCacheFlush.CSRPortIFUCacheFlush.control_value v d f a b c 5586%num (Fuint 1) [::(a || b || c) && (d || f)] Front ltac:(unfold CSRPortIFUCacheFlush.CSRPortIFUCacheFlush.targets; left;reflexivity))).
Qed.
Lemma seen (r l g a b c:bool) :
 Store.acc 5591%num x=[::a;b;c] ->
 Store.acc 5585%num x=[::g] ->
 Store.acc 142%num x=[::r] ->
 Store.acc 185%num x=[::l] ->
 Store.acc 5584%num x=[::(a || b || c) && (g || (r && l))].
Proof.
 move=> H5591 H5585 H142 H185.
 have Front:V.frontier_facts (view_types v) x (CSRPortIFUCacheSeen.CSRPortIFUCacheSeen.frontier r l g a b c).
 { unfold V.frontier_facts,CSRPortIFUCacheSeen.CSRPortIFUCacheSeen.frontier.
   constructor; first exact (conj (wt 5591%num 3 ltac:(vm_compute;reflexivity)) H5591).
   constructor; first exact (conj (wt 5585%num 1 ltac:(vm_compute;reflexivity)) H5585).
   constructor; first exact (conj (wt 142%num 1 ltac:(vm_compute;reflexivity)) H142).
   constructor; first exact (conj (wt 185%num 1 ltac:(vm_compute;reflexivity)) H185).
   constructor. }
 exact (proj2 (CSRPortIFUCacheSeen.CSRPortIFUCacheSeen.control_value v r l g a b c 5584%num (Fuint 1) [::(a || b || c) && (g || (r && l))] Front ltac:(unfold CSRPortIFUCacheSeen.CSRPortIFUCacheSeen.targets; left;reflexivity))).
Qed.
Lemma finish (r l f g:bool) :
 Store.acc 5587%num x=[::f] ->
 Store.acc 5585%num x=[::g] ->
 Store.acc 142%num x=[::r] ->
 Store.acc 185%num x=[::l] ->
 Store.acc 5660%num x=[::r && l || f || g].
Proof.
 move=> H5587 H5585 H142 H185.
 have Front:V.frontier_facts (view_types v) x (CSRPortIFUCacheDone.CSRPortIFUCacheDone.frontier r l f g).
 { unfold V.frontier_facts,CSRPortIFUCacheDone.CSRPortIFUCacheDone.frontier.
   constructor; first exact (conj (wt 5587%num 1 ltac:(vm_compute;reflexivity)) H5587).
   constructor; first exact (conj (wt 5585%num 1 ltac:(vm_compute;reflexivity)) H5585).
   constructor; first exact (conj (wt 142%num 1 ltac:(vm_compute;reflexivity)) H142).
   constructor; first exact (conj (wt 185%num 1 ltac:(vm_compute;reflexivity)) H185).
   constructor. }
 exact (proj2 (CSRPortIFUCacheDone.CSRPortIFUCacheDone.control_value v r l f g 5660%num (Fuint 1) [::r && l || f || g] Front ltac:(unfold CSRPortIFUCacheDone.CSRPortIFUCacheDone.targets; left;reflexivity))).
Qed.
End Edge.
Print Assumptions flush.
Print Assumptions seen.
End CSRPortIFUCacheFacts.
