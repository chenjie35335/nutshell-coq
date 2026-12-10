From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView DUTMemoryReportQueueEvent MemoryQueueControlEdge.
Module MemoryQueueAcceptedReportConditions.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module R:=DUTMemoryReportQueueEvent.DUTMemoryReportQueueEvent.
Theorem accepted_conditions q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (Q.enq_fire_wire q)(C.current_values(V.view_state after)))=false ->
 let s:=C.current_values(V.view_state after) in
 is_zero(Store.acc (1808%num) s)=false /\
 match q with
 | Q.LoadQueue=>is_zero(Store.acc (13%num) s)=false
 | Q.StoreQueue=>is_zero(Store.acc (13%num) s)=true /\ is_zero(Store.acc (11%num) s)=false
 end.
Proof.
 move=> Enabled. cbn zeta.
 have [e [d [f [r [w Facts]]]]]:=R.actual_accepted_report q choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Facts. destruct Facts as [Read [Write [_ [_ [_ [_ Fire]]]]]].
 rewrite Fire in Enabled.
 rewrite Read Write.
 destruct q; unfold R.reported in Enabled;
 case Response:(is_zero(Store.acc (1808%num)(C.current_values(V.view_state after)))) in Enabled |- *;
 destruct r,w; cbn in Enabled |- *; rewrite ?andbF ?andbT in Enabled; cbn in Enabled; try discriminate Enabled; repeat split; reflexivity.
Qed.
Print Assumptions accepted_conditions.
End MemoryQueueAcceptedReportConditions.
