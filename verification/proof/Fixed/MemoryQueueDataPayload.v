From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 MemoryDataQueueMemory MemoryDataQueuePorts MemoryDataQueueDataRAM RFPortLoadHistoryRAM
 MemoryQueueOccupancyCone MemoryQueueOccupancyStep MemoryQueuePayloadHistory MemoryQueueRunHistory
 MemoryQueuePayloadObservation MemoryDataBypass.
Module MemoryQueueDataPayload.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation previous_ram := (MemoryDataQueuePorts.MemoryDataQueuePorts.previous_ram).
Local Notation fire := (MemoryDataQueuePorts.MemoryDataQueuePorts.fire).
Local Notation is_load := (MemoryDataQueuePorts.MemoryDataQueuePorts.is_load).
Local Notation queue_full := (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.full).
Local Notation execute := (MemoryQueueRunHistory.MemoryQueueRunHistory.execute).
Local Notation pushed := (MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.pushed).
(* These selectors choose direction only. Data use the actual 64-bit
   arrays, independently of the metadata width arrays. *)
Definition queue (read:bool) := if read then MemoryDataQueueMemory.MemoryDataQueueMemory.LoadWidth
 else MemoryDataQueueMemory.MemoryDataQueueMemory.StoreWidth.
Definition data_cell (read:bool) mm := if read then RFPortLoadHistoryRAM.RFLoadRAM.cell mm
 else MemoryDataQueueDataRAM.MemoryDataQueueDataRAM.cell mm.
Definition payload (read:bool) packet := C.fit (Fuint 64)
 (Store.acc (if read then 9048%num else 9040%num) packet).
Definition output (read:bool) := if read then 11047%num else 10977%num.
Lemma kind read : is_load (queue read) = read.
Proof. by destruct read. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma update {choices phase previous sample states}
 (view:edge_view choices phase previous sample states)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states)
 read bit : Store.acc (fire (queue read)) (lane_store view) = [::bit] ->
 data_cell read (C.next_memories (view_state view)) =
 if bit then payload read (lane_store view) else data_cell read (previous_ram previous).
Proof.
 destruct read.
 - exact (RFPortLoadHistoryRAM.RFLoadRAM.update view Eval bit).
 - exact (MemoryDataQueueDataRAM.MemoryDataQueueDataRAM.update view Eval bit).
Qed.
Lemma old_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states) read :
 Store.acc (output read) (lane_store view) = data_cell read (previous_ram previous).
Proof.
 destruct read.
 - exact (RFPortLoadHistoryRAM.RFLoadRAM.old_value view Eval).
 - exact (MemoryDataQueueDataRAM.MemoryDataQueueDataRAM.old_value view Eval).
Qed.
Theorem history choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final state, execute choices start xs = Some final -> C.state_at [::] final = Some state ->
 Store.acc (queue_full read) (C.next_registers state) = [::true] ->
 exists packet, pushed choices (queue read) start xs packet /\
 data_cell read (C.next_memories state) = payload read packet.
Proof.
 move=> Init final state Trace Root Full.
 have Full' : Store.acc (queue_full (is_load (queue read))) (C.next_registers state) = [::true]
 by rewrite kind.
 refine (MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.history_general choices (queue read)
 (data_cell read) (payload read) _ init start xs Init final state Trace Root Full').
 move=> phase previous sample states view Eval bit Fire.
 exact (update view Eval read bit Fire).
Qed.
Theorem observed choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 execute choices start xs = Some previous ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 is_zero (Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty read) (lane_store view)) = true ->
 exists packet, pushed choices (queue read) start xs packet /\
 Store.acc (output read) (lane_store view) = payload read packet.
Proof.
 move=> Init phase previous sample states view Trace Eval Active.
 have Empty : MemoryDataBypass.MemoryDataBypass.empty_flag
 (MemoryDataQueueMemory.MemoryDataQueueMemory.link (queue read)) =
 MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty read by destruct read.
 have NotEmpty := MemoryQueuePayloadObservation.MemoryQueuePayloadObservation.full_when_nonempty
 view (queue read) ltac:(by rewrite Empty).
 rewrite kind in NotEmpty.
 have [old [filled [Root [Saved _]]]] := MemoryQueueRunHistory.MemoryQueueRunHistory.history
 choices read init start xs Init previous Trace.
 have Current : Store.acc (queue_full read) (lane_store view) = [::filled]
 by rewrite (MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry view read old Root) Saved.
 have Filled : filled = true.
 { destruct filled; first reflexivity. exact (False_rect _ (NotEmpty Current)). }
 rewrite Filled in Saved.
 have [packet [Found Contents]] := history choices read init start xs Init previous old Trace Root Saved.
 exists packet. split; first exact Found.
 have Read := old_value view Eval read.
 unfold MemoryDataQueuePorts.MemoryDataQueuePorts.previous_ram in Read.
 by rewrite Root Contents in Read.
Qed.
Print Assumptions observed.
Print Assumptions update.
Print Assumptions history.
End MemoryQueueDataPayload.
