From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic ResetExecution TLBExecution
 MemoryDataBypass MemoryDataQueueMemory MemoryDataQueueDequeue CheckerWiring
 MemoryQueueRunHistory MemoryQueuePayloadHistory MemoryQueuePayloadObservation.
Module MemoryQueuePayloadGenerated.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module P := LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation execute := (MemoryQueueRunHistory.MemoryQueueRunHistory.execute).
Local Notation link := (MemoryDataQueueMemory.MemoryDataQueueMemory.link).
Local Notation pop := (MemoryDataQueueDequeue.MemoryDataQueueDequeue.pop).
Local Notation packet_value := (MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.packet_value).
Local Notation pushed := (MemoryQueuePayloadHistory.MemoryQueuePayloadHistory.pushed).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
(* The final edge may enqueue a replacement while reading the old head.
   The witness ends before this edge and imposes no final push restriction. *)
Theorem from_generated choices inputs result f state :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 C.state_at [::] (C.final_state result) = Some state ->
 is_zero (Store.acc (MemoryDataBypass.MemoryDataBypass.empty_flag (link f)) (C.current_values state)) = true ->
 exists initial prefix sample packet,
 P.samples inputs = rcons prefix sample /\
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head (C.zero_sample lo_module_0_ports) (P.samples inputs)) true = Some initial /\
 pushed choices f initial prefix packet /\
 Store.acc (left_source (MemoryDataBypass.MemoryDataBypass.path (link f))) (C.current_values state) =
 packet_value f packet.
Proof.
 move=> Run Positive Root Active.
 have Raw := ResetExecution.ResetExecution.generated_run_original choices inputs result Run.
 have [initial [Init Execute]] := P.successful_run_exact_samples choices 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup Raw.
 have Generic : forall xs, 0 < size xs -> execute choices initial xs = Some (C.final_state result) ->
 exists prefix sample packet, xs = rcons prefix sample /\ pushed choices f initial prefix packet /\
 Store.acc (left_source (MemoryDataBypass.MemoryDataBypass.path (link f))) (C.current_values state) =
 packet_value f packet.
 { elim/last_ind => [|xs sample IH] Bound Trace; first discriminate.
   unfold MemoryQueueRunHistory.MemoryQueueRunHistory.execute in Trace.
   rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs initial) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before sample false) => [after|] in Trace; last discriminate.
   change (Some after = Some (C.final_state result)) in Trace.
   have Same := Some_inj Trace. subst after.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   have At := view_root v. rewrite Root in At. have Same := Some_inj At.
   have ActualFull : is_zero (Store.acc (MemoryDataBypass.MemoryDataBypass.empty_flag (link f)) (lane_store v)) = true.
   { unfold lane_store. rewrite -Same. exact Active. }
   have [packet [Found Value]] := MemoryQueuePayloadObservation.MemoryQueuePayloadObservation.observed
    choices f _ initial xs Init _ _ _ _ v Pre Ev ActualFull.
   exists xs,sample,packet. split; first reflexivity. split; first exact Found.
   rewrite Same. exact Value. }
 have Length : size (P.samples inputs) = R.input_count inputs.
 { unfold P.samples. by rewrite size_map size_iota. }
 have [prefix [sample [packet [Eq [Found Value]]]]] :=
 Generic (P.samples inputs) ltac:(by rewrite Length) Execute.
 exists initial,prefix,sample,packet. exact (conj Eq (conj Init (conj Found Value))).
Qed.
Print Assumptions from_generated.
End MemoryQueuePayloadGenerated.
