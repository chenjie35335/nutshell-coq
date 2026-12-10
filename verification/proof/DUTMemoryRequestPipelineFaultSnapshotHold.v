From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryRequestPipelineNextFault DUTMemoryRequestPipelineSnapshotStep.
Module DUTMemoryRequestPipelineFaultSnapshotHold.
Theorem current_fault_preserves_snapshots choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 (Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] \/Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true]) ->
 forall l,Store.acc(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.reg l)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Fault l.
 rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault)
 (DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault)in Fault.
 have[Entries Address]:=DUTMemoryRequestPipelineNextFault.DUTMemoryRequestPipelineNextFault.next_fault_blocks_snapshots view Fault.
 apply(DUTMemoryRequestPipelineSnapshotStep.DUTMemoryRequestPipelineSnapshotStep.current_hold choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before view after l).
 destruct l;first exact Address;exact Entries.
Qed.
Print Assumptions current_fault_preserves_snapshots.
End DUTMemoryRequestPipelineFaultSnapshotHold.
