From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CacheNoCaptureIdleStep FetchCacheResponseEnqueueClear EXMemoryReportExecutionAncestor CacheFakeProtocolInitialization.
Module CacheIdleNoCaptureSpan.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=CacheFakeProtocolBindings.CacheFakeProtocolBindings.
Module Init:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem idle_link choices initial whole before after:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 5591%num(A.lane_store(P.actual choices before))=zeros 3 ->
 is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 5591%num(A.lane_store(P.actual choices after))=zeros 3.
Proof.
 move=>Link Idle Quiet.
 destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix Trace].
 cbn[P.actual P.point_of]in Idle,Quiet|-*.
 have Next:=CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_no_capture_next v0 Idle Quiet.
 have Carry:=A.lane_current_carry v1 5591%num 3 158%num
 B.state_decl_prefix B.state_decl_suffix(V.view_state v0)(V.view_root v0)
 B.state_decl_split B.state_decl_after Init.state_pending_frame.
 by rewrite Carry Next.
Qed.
(* A finite interval in the same actual execution, retaining all reset and
   redirect edges. The interval records absence of new cache captures. *)
Inductive span choices initial whole:P.point choices->P.point choices->Prop:=
| stay:forall point,span choices initial whole point point
| step:forall first before after,
 span choices initial whole first before ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before)))=true ->
 span choices initial whole first after.
Theorem idle_no_enqueue choices initial whole first last:
 span choices initial whole first last ->
 Store.acc 5591%num(A.lane_store(P.actual choices first))=zeros 3 ->
 Store.acc 5591%num(A.lane_store(P.actual choices last))=zeros 3 /\
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices last)))=true.
Proof.
 move=>Path. induction Path as[point|first before after Path IH Link Quiet];move=>Idle.
 - split;first exact Idle.
   exact(FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue(P.actual choices point)Idle).
 - have[Before _]:=IH Idle.
   have After:=idle_link _ _ _ _ _ Link Before Quiet.
   split;first exact After.
   exact(FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue(P.actual choices after)After).
Qed.
Print Assumptions idle_no_enqueue.
End CacheIdleNoCaptureSpan.
