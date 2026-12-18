From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts.
From NutFixed Require Import SharedCircuitAliases FixedNutCoreModel UpdatedStatic ResetExecution TLBExecution
 TLBAddressQueueMemory TLBAddressQueuePorts TLBAddressQueueInitial TLBAddressQueueEdge.
Module TLBAddressQueueBounds.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import LoRunPrefixSamples.LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane
 TLBAddressQueueMemory.TLBAddressQueueMemory TLBAddressQueuePorts.TLBAddressQueuePorts
 TLBAddressQueueEdge.TLBAddressQueueEdge.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Local Notation execute := ProtocolRun.execute.
(* All cells satisfy the address range, so no occupancy, packet ownership,
   request-count, VM or ISA assumption is needed for this invariant. *)
Theorem history choices init initial xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some initial ->
 forall states, execute choices initial xs states ->
 exists state, C.state_at [::] states = Some state /\
 forall l, all_bounded l (C.next_memories state).
Proof.
 move=> Initialize. elim/last_ind: xs => [|xs sample IH] states Trace.
 - change (Some initial = Some states) in Trace. have Equal := Some_inj Trace. subst states.
   have [state [Root Zero]] := TLBAddressQueueInitial.TLBAddressQueueInitial.generated_initial_memory
    choices F.Initial [::] init initial Initialize.
   exists state. split; first exact Root.
   move=> l address. rewrite (Zero l address). split; [exact (size_zeros 64)|exact (high_zeros 32 64)].
 - unfold ProtocolRun.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs initial)=>[before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before sample false)=>[after|] in Trace; last discriminate.
   change (Some after = Some states) in Trace. have Equal := Some_inj Trace. subst states.
   have [old [OldRoot Bounds]] := IH before Pre.
   have [view _] := successful_edge_view _ _ _ _ _ Ev.
   exists (view_state view). split; first exact (view_root view).
   move=> l. apply (update_all view Ev l).
   unfold previous_ram. rewrite OldRoot. exact (Bounds l).
Qed.
Theorem generated_memory choices inputs result :
 generated_lo_run choices inputs = Some result ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\
 forall l, all_bounded l (C.next_memories state).
Proof.
 move=> Run.
 have Raw := ResetExecution.ResetExecution.generated_run_original _ _ _ Run.
 have [initial [Init Execute]] := successful_run_exact_samples choices 0%num [::lo_module_0]
  lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup Raw.
 exact (history choices _ initial (samples inputs) Init _ Execute).
Qed.
Lemma positive_last (xs:seq C.sample) : 0 < size xs -> exists prefix sample, xs = rcons prefix sample.
Proof. case: xs /lastP => [|prefix sample] Positive; first discriminate. by exists prefix,sample. Qed.
Theorem generated_reads choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\
 forall l, bounded (Store.acc (ram l) (C.current_values state)).
Proof.
 move=> Run Positive.
 have Raw := ResetExecution.ResetExecution.generated_run_original _ _ _ Run.
 have [initial [Init Execute]] := successful_run_exact_samples choices 0%num [::lo_module_0]
  lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup Raw.
 have Length : size (samples inputs) = R.input_count inputs by rewrite /samples size_map size_iota.
 have [prefix [sample Hist]] := positive_last (samples inputs) ltac:(by rewrite Length).
 change (execute choices initial (samples inputs) (C.final_state result)) in Execute.
 rewrite Hist in Execute. have [before [Pre Last]] := ProtocolRun.split_last _ _ _ _ _ Execute.
 have [old [OldRoot Bounds]] := history choices _ initial prefix Init _ Pre.
 have [view _] := successful_edge_view _ _ _ _ _ Last.
 exists (view_state view). split; first exact (view_root view).
 move=> l. apply (read_bounded view Last l).
 unfold previous_ram. rewrite OldRoot. exact (Bounds l).
Qed.
End TLBAddressQueueBounds.
Print Assumptions TLBAddressQueueBounds.history.
Print Assumptions TLBAddressQueueBounds.generated_memory.
Print Assumptions TLBAddressQueueBounds.generated_reads.
