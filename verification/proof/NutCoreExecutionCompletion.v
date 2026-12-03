From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastLoEvaluation FastLoSegments NutCoreSegmentSetup NutCoreSegmentCertificates NutCoreSegmentCode NutCoreSegmentPending NutCoreSegmentInitial NutCoreSegmentStart NutCoreInitializationSome NutCoreSegmentChain EmptyRunComposition.
Definition nut_original_settle fuel := FR.settle nut_witness_choices FF.Initial [::]
 [::lo_module_0] nut_seg_memories Store.empty nut_seg_child fuel
 (FC.pending lo_module_0_stmts) nut_seg_known nut_seg_store_value
 (FC.type_env lo_module_0_ports lo_module_0_stmts) [::].
Local Opaque nut_segment_code nut_seg_store_value nut_seg_types_value nut_seg_memories nut_seg_known nut_seg_start_known.
Lemma nut_segment_finish_is_original fuel :
 nut_segment_finish fuel nut_seg_start=nut_original_settle fuel.
Proof.
 unfold nut_segment_finish,segment_finish,decode_segment.
 cbn [seg_todo seg_known seg_cache seg_store seg_types seg_children].
 rewrite (fast_settle_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ nut_seg_start_cache).
 rewrite nut_seg_start_code nut_seg_start_known_correct.
 change(FR.settle nut_witness_choices FF.Initial [::] [::lo_module_0]
  nut_seg_memories Store.empty nut_seg_child fuel (FC.pending lo_module_0_stmts)
  nut_seg_known nut_seg_store_value nut_seg_types_value [::]=nut_original_settle fuel).
 rewrite nut_seg_types_value_correct -nut_seg_compressed_types_correct. reflexivity.
Qed.
Lemma nut_actual_pending_count : size(FC.pending lo_module_0_stmts)=57590%nat.
Proof.
 rewrite -nut_segment_pending_code_correct size_map.
 Time vm_compute. reflexivity.
Qed.
Definition nut_initial_guard :=
 all(fun p=>FC.explicit(FC.port_type p)) lo_module_0_ports && all FC.supported lo_module_0_stmts &&
 uniq(map FC.port_id lo_module_0_ports ++ flatten(map FC.declared lo_module_0_stmts)) &&
 uniq(flatten(map FC.drivers lo_module_0_stmts)) && FC.valid_sample lo_module_0_ports nut_seg_inputs.
Definition nut_final_outputs := map FC.port_id(filter(fun p=> ~~ FC.is_input p)lo_module_0_ports).
Local Opaque lo_module_0_stmts lo_module_0_ports nut_seg_inputs.
Theorem nut_initial_eval_from_settlement s types known children :
 nut_initial_guard=true ->
 nut_original_settle 57590=Some(s,types,known,children) ->
 FC.all_known nut_final_outputs known=true ->
 exists state, FR.eval_module nut_witness_choices FF.Initial 1 [::lo_module_0]
  0%num [::] [::] nut_seg_inputs true=Some state.
Proof.
 intros Guard Settled Ready.
 have [regs Initialized] := nut_seg_actual_initialization_start_store.
 exists (([::],FC.ModuleState s nut_seg_memories regs nut_seg_memories Store.empty)::children).
 cbn [FR.eval_module FC.find_module FC.module_id lo_module_0].
 rewrite eqxx. cbn [lo_module_0].
 fold nut_initial_guard. rewrite Guard.
 unfold nut_seg_initial_registers in Initialized. rewrite Initialized.
 Transparent nut_seg_memories nut_seg_known.
 change((match nut_original_settle (size(FC.pending lo_module_0_stmts)) with
 | Some(s',types',known',children') =>
   if FC.all_known nut_final_outputs known' then
    Some(([::],FC.ModuleState s' nut_seg_memories regs nut_seg_memories Store.empty)::children')
   else None
 | None=>None end)=Some(([::],FC.ModuleState s nut_seg_memories regs nut_seg_memories Store.empty)::children)).
 rewrite nut_actual_pending_count Settled Ready. reflexivity.
Qed.
Transparent lo_module_0_ports nut_seg_inputs.
Local Opaque FR.eval_module FR.run_circuit.
Lemma nut_empty_input_shape : initial_input_shape lo_module_0_ports [::lo_module_0] nut_empty_inputs=true.
Proof.
 change(uniq [::0%num] && uniq(map fst nut_empty_inputs) &&
  (size nut_empty_inputs==size(filter FC.is_input lo_module_0_ports)) &&
  all(fun p=>match FC.lookup (FC.port_id p) nut_empty_inputs with
   Some xs=>size xs==0 | None=>false end)(filter FC.is_input lo_module_0_ports)=true).
 vm_compute. reflexivity.
Qed.
Lemma nut_circuit_shape : generated_lo_circuit=@Fcircuit VarOrder.T 0%num [::lo_module_0].
Proof. reflexivity. Qed.
Lemma nut_module_count : size[::lo_module_0]=1%nat.
Proof. reflexivity. Qed.
Lemma nut_reset_sample_shape : FC.zero_sample lo_module_0_ports=nut_seg_inputs.
Proof. unfold nut_seg_inputs. reflexivity. Qed.
Lemma nut_empty_run_from_initial_eval state :
 FR.eval_module nut_witness_choices FF.Initial 1 [::lo_module_0]
 0%num [::] [::] nut_seg_inputs true=Some state ->
 FR.run_circuit nut_witness_choices generated_lo_circuit nut_empty_inputs=Some(FC.Execution state 0).
Proof.
 intros Initialized. rewrite nut_circuit_shape.
 apply(empty_run_from_initial nut_witness_choices 0%num [::lo_module_0]
  lo_module_0_ports lo_module_0_stmts nut_empty_inputs state).
 - reflexivity.
 - exact nut_empty_input_count.
 - exact nut_empty_input_shape.
 - rewrite nut_module_count nut_reset_sample_shape. exact Initialized.
Qed.
Theorem nut_empty_run_from_settlement s types known children :
 nut_initial_guard=true ->
 nut_segment_finish 57590 nut_seg_start=Some(s,types,known,children) ->
 FC.all_known nut_final_outputs known=true ->
 exists result,FR.run_circuit nut_witness_choices generated_lo_circuit nut_empty_inputs=Some result.
Proof.
 intros Guard Settled Ready.
 rewrite nut_segment_finish_is_original in Settled.
 have [state Eval] := nut_initial_eval_from_settlement s types known children Guard Settled Ready.
 exists(FC.Execution state 0). exact(nut_empty_run_from_initial_eval state Eval).
Qed.
Print Assumptions nut_empty_run_from_settlement.
