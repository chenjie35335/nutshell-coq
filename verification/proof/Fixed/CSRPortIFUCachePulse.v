From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCacheFlushRegister CSRPortIFUCacheStep CSRPortIFUCacheStateCone CSRPortIFUCacheMarkTypes
 CSRPortIFUCacheSeenBits CSRPortIFUCacheFlushBits CSRPortIFUCacheFacts CSRPortIFUCacheLaws.
Module CSRPortIFUCachePulse.
Export SharedCircuitAliases.ExportCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheLaws.CSRPortIFUCacheLaws.
Definition occupied x:=busy (Store.acc 5591%num x).
Definition kill x:=lsb (Store.acc 5587%num x).
Definition seen x:=lsb (Store.acc 5585%num x).
Definition active x:=occupied x && ~~kill x.
Definition sane x:=occupied x && seen x=false.
Definition incoming x:=lsb (Store.acc 5669%num x).
Definition reset x:= ~~is_zero (Store.acc 157%num x).
Definition reply x:= Store.acc 5591%num x == [::true;false;true].
Definition send x:=lsb (Store.acc 142%num x) && lsb (Store.acc 185%num x).
Definition advance x y d:=
 occupied y=(~~reset x && (if occupied x then ~~(reply x && (send x || kill x || seen x)) else incoming x)) /\
 kill y=(~~reset x && (occupied x && (d || kill x))) /\
 seen y=(~~reset x && (occupied x && (seen x || send x))) /\
 Store.acc 5597%num x=[::~~occupied x] /\ Store.acc 5596%num x=[::reply x && ~~kill x].
Lemma field_value te store front id typ word :
 V.frontier_facts te store front -> List.In (id,(typ,word)) front -> Store.acc id store = word.
Proof.
 move=> Facts Member. unfold V.frontier_facts in Facts.
 exact (proj2 ((proj1 (List.Forall_forall _ _) Facts) _ Member)).
Qed.
Lemma index (a b c:bool):([::a;b;c] == [::true;false;true])=(a && ~~b && c).
Proof. by destruct a,b,c. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem physical choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) (d r l:bool):
 let x:=lane_store view in
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 140%num x=[::d;d] -> Store.acc 142%num x=[::r] -> Store.acc 185%num x=[::l] ->
 advance x (C.next_registers (view_state view)) d.
Proof.
 move=> x Init Trace D Ready Live.
 have [accept [mmio [mr [mp [ir [ip [release [a [b [c [Front Next]]]]]]]]]]] :=
   CSRPortIFUCacheStep.CSRPortIFUCacheStep.actual _ _ _ _ _ _ _ _ view Init Trace.
 have State:Store.acc 5591%num x=[::a;b;c]:=field_value _ _ _ 5591%num (Fuint 3) [::a;b;c] Front (or_introl Logic.eq_refl).
 have Accept:Store.acc 5669%num x=[::accept]:=field_value _ _ _ 5669%num (Fuint 1) [::accept] Front (or_intror (or_introl Logic.eq_refl)).
 have Release:Store.acc 5660%num x=[::release]:=field_value _ _ _ 5660%num (Fuint 1) [::release] Front
  ltac:(unfold CSRPortIFUCacheStateCone.CSRPortIFUCacheStateCone.frontier;do 7 right;left;reflexivity).
 have [g Seen]:=CSRPortIFUCacheSeenBits.CSRPortIFUCacheSeenBits.current _ _ _ _ _ _ _ _ view Init Trace.
 have [f Flush]:=CSRPortIFUCacheFlushBits.CSRPortIFUCacheFlushBits.current _ _ _ _ _ _ _ _ view Init Trace.
 have wt:=CSRPortIFUCacheMarkTypes.CSRPortIFUCacheMarkTypes.widths (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view).
 have G:=CSRPortIFUCacheSeenBits.CSRPortIFUCacheSeenBits.saved view (wt 5584%num 1 ltac:(vm_compute;reflexivity)).
 have H:=CSRPortIFUCacheFlushRegister.CSRPortIFUCacheFlushRegister.next_value view (wt 5586%num 1 ltac:(vm_compute;reflexivity)).
 rewrite (CSRPortIFUCacheFacts.CSRPortIFUCacheFacts.seen view r l g a b c State Seen Ready Live) in G.
 rewrite (CSRPortIFUCacheFacts.CSRPortIFUCacheFacts.flush view d f a b c State Flush D) in H.
 rewrite (CSRPortIFUCacheFacts.CSRPortIFUCacheFacts.finish view r l f g Flush Seen Ready Live) in Release.
 injection Release as Eq. subst release.
 have Outputs:=CSRPortIFUCacheFacts.CSRPortIFUCacheFacts.output view f a b c State Flush.
 unfold advance,occupied,reset,send,kill,seen,incoming,reply.
 unfold x in State,Accept,Ready,Live |- *.
 rewrite State Accept Ready Live Flush Seen bits3 index Next G H.
 case:(is_zero (Store.acc 157%num _)).
 - rewrite change_busy. exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl Outputs))).
 exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl Outputs))).
Qed.
Print Assumptions physical.
End CSRPortIFUCachePulse.
