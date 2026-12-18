From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualFinalEdge
 MemoryQueueOccupancyCone MemoryQueuePayloadHistory MemoryQueueDataPayload.
Module MemoryQueueDataGenerated.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module P := LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation queue := (MemoryQueueDataPayload.MemoryQueueDataPayload.queue).
Local Notation output := (MemoryQueueDataPayload.MemoryQueueDataPayload.output).
Local Notation payload := (MemoryQueueDataPayload.MemoryQueueDataPayload.payload).
Local Notation pushed := (MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.pushed).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem from_generated choices inputs result read state :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 C.state_at [::] (C.final_state result) = Some state ->
 is_zero (Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty read) (C.current_values state)) = true ->
 exists initial prefix sample packet,
 P.samples inputs = rcons prefix sample /\ ProtocolRun.initial_run choices inputs initial /\
 pushed choices (queue read) initial prefix packet /\
 Store.acc (output read) (C.current_values state) = payload read packet.
Proof.
 move=> Run Positive Root Active.
 have [initial [prefix [sample [previous [view [Eq [Init [Before Eval]]]]]]]] :=
 ActualFinalEdge.ActualFinalEdge.generated choices inputs result Run Positive.
 have At := view_root view. rewrite Root in At. injection At as Same.
 have ActualFull : is_zero (Store.acc (MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.empty read) (lane_store view)) = true.
 { unfold lane_store. rewrite -Same. exact Active. }
 have [packet [Found Value]] := MemoryQueueDataPayload.MemoryQueueDataPayload.observed
 choices read _ initial prefix Init _ _ _ _ view Before Eval ActualFull.
 exists initial,prefix,sample,packet. split; first exact Eq. split; first exact Init.
 split; first exact Found. rewrite Same. exact Value.
Qed.
Print Assumptions from_generated.
End MemoryQueueDataGenerated.
