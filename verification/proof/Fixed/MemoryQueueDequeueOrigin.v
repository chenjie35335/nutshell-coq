From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 MemoryDataQueueDequeue MemoryDataBypass MemoryDataQueueMemory MemoryDataQueuePorts MemoryQueueOccupancyCone
 MemoryQueueOccupancyStep MemoryQueueControlBits MemoryQueueRunHistory MemoryQueueGeneratedOrigin.
Module MemoryQueueDequeueOrigin.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportExpression.
Module R := LoFormalCircuit.LoFormalCircuit.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem full_when_pop {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) f :
 Store.acc (MemoryDataQueueDequeue.MemoryDataQueueDequeue.pop f) (lane_store view) = [::true] ->
 Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full
 (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f)) (lane_store view) <> [::false].
Proof.
 move=> Pop Full.
 have Nonempty := MemoryDataQueueDequeue.MemoryDataQueueDequeue.nonempty
 (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) f Pop.
 have [pushed [popped Front]] := MemoryQueueControlBits.MemoryQueueControlBits.frontier view
 (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f) false Full.
 have [_ Empty] := MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.control_value
 choices phase [::] (view_types view) (lane_store view)
 (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f) false pushed popped
 (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f))
 (Fuint 1) [::true] Front
 (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.equations view
 (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f)) ltac:(by left).
 have Same : MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty
 (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f) =
 MemoryDataBypass.MemoryDataBypass.empty_flag (MemoryDataQueueMemory.MemoryDataQueueMemory.link f)
 by destruct f.
 rewrite Same in Empty.
 rewrite Empty in Nonempty. discriminate.
Qed.
Theorem actual_origin choices inputs result phase previous sample
 (view:edge_view choices phase previous sample (C.final_state result)) f :
 generated_lo_run choices inputs = Some result ->
 Store.acc (MemoryDataQueueDequeue.MemoryDataQueueDequeue.pop f) (lane_store view) = [::true] ->
 exists initial,
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head (C.zero_sample lo_module_0_ports)
 (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true = Some initial /\
 MemoryQueueRunHistory.MemoryQueueRunHistory.pushed choices
 (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f) initial
 (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Proof.
 move=> Run Pop.
 exact (MemoryQueueGeneratedOrigin.MemoryQueueGeneratedOrigin.from_generated
 choices inputs result (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load f)
 (view_state view) Run (view_root view) (full_when_pop view f Pop)).
Qed.
Print Assumptions actual_origin.
Print Assumptions full_when_pop.
End MemoryQueueDequeueOrigin.
