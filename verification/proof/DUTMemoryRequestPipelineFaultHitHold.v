From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryRequestPipelineFaultSnapshotHold DUTMemoryRequestPipelineFaultQueryHold DUTMemoryRequestPipelineSnapshotAliasBindings DUTMemoryRequestPipelineHitCongruence.
Module DUTMemoryRequestPipelineFaultHitHold.
Theorem fault_live_same_satp_hit_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 (Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] \/Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true]) ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3603%num(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Fault Active Satp.
 have Snapshot:=DUTMemoryRequestPipelineFaultSnapshotHold.DUTMemoryRequestPipelineFaultSnapshotHold.current_fault_preserves_snapshots choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after Fault.
 have Query:=DUTMemoryRequestPipelineFaultQueryHold.DUTMemoryRequestPipelineFaultQueryHold.current_fault_live_query_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after Fault Active.
 have QueryAlias:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 after)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)Query. }
 have AliasHold l:Store.acc(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.port l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.port l)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.actual_alias after l)(DUTMemoryRequestPipelineSnapshotAliasBindings.DUTMemoryRequestPipelineSnapshotAliasBindings.actual_alias view l)(Snapshot l). }
 exact(DUTMemoryRequestPipelineHitCongruence.DUTMemoryRequestPipelineHitCongruence.hit_same_snapshot after view QueryAlias Satp(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Address)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry3)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry2)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry1)(AliasHold DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry0)).
Qed.
Print Assumptions fault_live_same_satp_hit_holds.
End DUTMemoryRequestPipelineFaultHitHold.
