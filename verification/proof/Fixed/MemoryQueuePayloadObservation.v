From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 MemoryDataBypass MemoryDataQueueMemory MemoryDataQueuePorts MemoryDataQueueEdge
 MemoryDataQueueDequeue MemoryQueueOccupancyCone MemoryQueueOccupancyStep
 MemoryQueueRunHistory MemoryQueueDequeueOrigin MemoryQueuePayloadHistory MemoryQueueControlBits CheckerWiring.
Module MemoryQueuePayloadObservation.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation is_load := (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load).
Local Notation link := (MemoryDataQueueMemory.MemoryDataQueueMemory.link).
Local Notation pop := (MemoryDataQueueDequeue.MemoryDataQueueDequeue.pop).
Local Notation queue_full := (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full).
Local Notation packet_value := (MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.packet_value).
Local Notation pushed := (MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.pushed).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma full_when_nonempty {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) f :
 is_zero (Store.acc (MemoryDataBypass.MemoryDataBypass.empty_flag (link f)) (lane_store view)) = true ->
 Store.acc (queue_full (is_load f)) (lane_store view) <> [::false].
Proof.
 move=> Active Full.
 have [p [q Front]] := MemoryQueueControlBits.MemoryQueueControlBits.frontier view (is_load f) false Full.
 have [_ Empty] := MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.control_value
 choices phase [::] (view_types view) (lane_store view) (is_load f) false p q
 (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty (is_load f)) (Fuint 1) [::true]
 Front (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.equations view (is_load f)) ltac:(by left).
 have Same : MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty (is_load f) =
 MemoryDataBypass.MemoryDataBypass.empty_flag (link f) by destruct f.
 rewrite Same in Empty. rewrite Empty in Active. discriminate.
Qed.
Theorem observed choices f init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 MemoryQueueRunHistory.MemoryQueueRunHistory.execute choices start xs = Some previous ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 is_zero (Store.acc (MemoryDataBypass.MemoryDataBypass.empty_flag (link f)) (lane_store view)) = true ->
 exists packet, pushed choices f start xs packet /\
 Store.acc (left_source (MemoryDataBypass.MemoryDataBypass.path (link f))) (lane_store view) =
 packet_value f packet.
Proof.
 move=> Init phase previous sample states view Trace Eval Active.
 have Nonempty := full_when_nonempty view f Active.
 have [old [filled [Root [Saved _]]]] := MemoryQueueRunHistory.MemoryQueueRunHistory.history
 choices (is_load f) init start xs Init previous Trace.
 have Current : Store.acc (queue_full (is_load f)) (lane_store view) = [::filled]
 by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry view (is_load f) old Root) Saved.
 have Filled : filled = true.
 { destruct filled; first reflexivity. exact (False_rect _ (Nonempty Current)). }
 rewrite Filled in Saved.
 have [packet [Found Contents]] := MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.history
 choices f init start xs Init previous old Trace Root Saved.
 exists packet. split; first exact Found.
 have Read := MemoryDataQueueEdge.MemoryDataQueueEdge.from_ram view Eval f Active.
 unfold MemoryDataQueuePorts.MemoryDataQueuePorts.previous_ram in Read.
 rewrite Root Contents in Read.
 unfold MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.packet_value in Read.
 rewrite CheckerWiring.fitted_twice in Read.
 exact Read.
Qed.
Theorem observed_pop choices f init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 MemoryQueueRunHistory.MemoryQueueRunHistory.execute choices start xs = Some previous ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 Store.acc (pop f) (lane_store view) = [::true] ->
 exists packet, pushed choices f start xs packet /\
 Store.acc (left_source (MemoryDataBypass.MemoryDataBypass.path (link f))) (lane_store view) =
 packet_value f packet.
Proof.
 move=> Init phase previous sample states view Trace Eval Pop.
 exact (observed choices f init start xs Init _ _ _ _ view Trace Eval
 (MemoryDataQueueDequeue.MemoryDataQueueDequeue.nonempty
 (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) f Pop)).
Qed.
Print Assumptions observed_pop.
Print Assumptions observed.
End MemoryQueuePayloadObservation.
