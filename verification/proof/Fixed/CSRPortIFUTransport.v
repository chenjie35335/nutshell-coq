From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution ActualEdgeSnapshot CSRPortIFUCachePulse
 CSRPortIFUCacheBridge CSRPortIFUTags CSRPortIFUTagStep CSRPortIFUTagRoute CSRPortIFUValidCell
 CSRPortIFUDirect CSRPortIFULine CSRPortPCFetchResponse CSRPortPCFetchWalk CSRPortIFUFlow.
Module CSRPortIFUTransport.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUTags.CSRPortIFUTags
 CSRPortIFULine.CSRPortIFULine CSRPortPCFetchResponse.CSRPortPCFetchResponse
 CSRPortIFUFlow.CSRPortIFUFlow.
Definition active:=CSRPortIFUCachePulse.CSRPortIFUCachePulse.active.
Definition live z:=lsb (Store.acc 5709%num z).
Definition cached z:=packet (Store.acc 5565%num z).
Definition held z:=packet (Store.acc 5697%num z).
Definition cache z:=if active z then Some (cached z) else None.
Definition relay z:=if live z then Some (held z) else None.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation y:=(LoCircuit.next_registers (view_state v)).
Lemma carry_over st:LoCircuit.state_at [::] previous=Some st ->
 cache x=cache (LoCircuit.next_registers st) /\ relay x=relay (LoCircuit.next_registers st).
Proof.
 move=> Root.
 have A:=proj2 (CSRPortIFUCacheBridge.CSRPortIFUCacheBridge.link v _ Root).
 have B:=carry v Cache _ Root. have D:=carry v Relay _ Root.
 have E:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry v CSRPortIFUValidCell.CSRPortIFUValidCell.Live _ Root.
 cbn [reg] in B,D. cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in E.
 by rewrite /cache /active /cached /relay /live /held A B D E;split.
Qed.
Lemma response:CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload x=cached x.
Proof.
 have H:=capture (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
 have Q:=CSRPortIFUDirect.CSRPortIFUDirect.quiet v.
 unfold lane_store in Q. rewrite /reply Q in H. exact H.
Qed.
Lemma placed:cached y=(if take x then (if vm x then held x else line x) else cached x).
Proof.
 have A:=CSRPortIFUTagStep.CSRPortIFUTagStep.step v Cache.
 cbn [reg CSRPortIFUTagStep.CSRPortIFUTagStep.gate CSRPortIFUTagStep.CSRPortIFUTagStep.incoming] in A.
 rewrite /cached A shrink /take.
 case:(is_zero (Store.acc 5630%num _));first reflexivity.
 rewrite (CSRPortIFUTagRoute.CSRPortIFUTagRoute.route v) shrink /vm.
 case:(is_zero (Store.acc 5851%num _));first reflexivity.
 exact (actual v).
Qed.
Lemma captured:held y=(if load x then line x else held x).
Proof.
 have A:=CSRPortIFUTagStep.CSRPortIFUTagStep.step v Relay.
 cbn [reg CSRPortIFUTagStep.CSRPortIFUTagStep.gate CSRPortIFUTagStep.CSRPortIFUTagStep.incoming] in A.
 rewrite /held A shrink /load.
 case:(is_zero (Store.acc 5860%num _));first reflexivity.
 exact (actual v).
Qed.
End Edge.
Print Assumptions placed.
Print Assumptions captured.
End CSRPortIFUTransport.
