From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreExecutionWitness FastLoEvaluation FastLoSegments NutCoreSegmentSetup NutCoreSegmentInitial NutCoreSegmentStart NutCoreInitializationSome NutCoreInitialKnownWidths NutCoreInitialMemoryWidths KnownStoreWidths CSRReplayStaticAction CSRReplayStaticSchedule CSRReplayStaticSegments CSRReplayStaticInitial128.
Module CSRReplayInitial128Success.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma actual_seed_known : NutCoreSegmentStart.nut_seg_start_known = CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known.
Proof.
 unfold NutCoreSegmentStart.nut_seg_start_known, NutCoreSegmentSetup.nut_seg_inputs,
  CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known.
 rewrite /LoCircuit.LoCircuit.zero_sample ?map_map.
 rewrite <- FastLoSegments.register_ids_filter.
 rewrite NutCoreSegmentCertificates.nut_segment_registers_correct
  NutCoreSegmentCode.nut_segment_register_ids_correct.
 reflexivity.
Qed.
Lemma actual_seed_types : NutCoreSegmentInitial.nut_seg_types_value =
 LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts.
Proof.
 rewrite NutCoreSegmentInitial.nut_seg_types_value_correct.
 symmetry. exact NutCoreSegmentInitial.nut_seg_compressed_types_correct.
Qed.
Lemma actual_seed_typed : KnownStoreWidths.KnownStoreWidths.typed_known
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule)
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule)
 NutCoreSegmentStart.nut_seg_store_value.
Proof.
 cbn [CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule
  CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known].
 rewrite <- actual_seed_types, <- actual_seed_known.
 exact NutCoreInitialKnownWidths.NutCoreInitialKnownWidths.actual_initial_known_typed.
Qed.
Lemma actual_initial_memories_typed : CSRReplayStaticAction.CSRReplayStaticAction.memories_typed NutCoreSegmentSetup.nut_seg_memories.
Proof.
 move=>mem Member address.
 exact (NutCoreInitialMemoryWidths.NutCoreInitialMemoryWidths.actual_initial_memory_word_width mem address Member).
Qed.
Lemma actual_seed_pending : List.incl
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule)
 NutCoreModel.lo_module_0_stmts.
Proof.
 cbn [CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_todo].
 rewrite FastLoEvaluation.fast_pending_correct.
 move=>st Member. apply List.filter_In in Member. exact (proj1 Member).
Qed.
Theorem actual_initialized_prefix128 : exists regs next next_store,
 NutCoreSegmentSetup.nut_seg_initial_registers = Some (NutCoreSegmentStart.nut_seg_store_value,regs) /\
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.prefix128 = Some next /\
 FastLoSegments.segment_advance NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::]
 [::NutCoreModel.lo_module_0] NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child 128
 (CSRReplayStaticSegments.CSRReplayStaticSegments.with_store
  CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule NutCoreSegmentStart.nut_seg_store_value [::]) =
 Some (CSRReplayStaticSegments.CSRReplayStaticSegments.with_store next next_store [::]) /\
 KnownStoreWidths.KnownStoreWidths.typed_known
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types next)
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known next) next_store.
Proof.
 have [regs Initialized]:=NutCoreInitializationSome.nut_seg_actual_initialization_start_store.
 have [next Prefix]:=CSRReplayStaticInitial128.CSRReplayStaticInitial128.actual_prefix128_exists.
 have Cache : FastLoEvaluation.known_cache_agrees
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule)
  (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_cache CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule).
 { exact (FastLoEvaluation.build_known_cache_correct CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known). }
 have [next_store [Run Typed]]:=CSRReplayStaticSegments.CSRReplayStaticSegments.checked_prefix_success
  NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::] [::NutCoreModel.lo_module_0]
  NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child 128
  CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule next NutCoreSegmentStart.nut_seg_store_value [::]
  actual_seed_pending Cache Prefix NutCoreExecutionWitness.nut_witness_choices_well_formed
  actual_seed_typed actual_initial_memories_typed.
 exists regs,next,next_store. split; first exact Initialized. split; first exact Prefix. split; [exact Run|exact Typed].
Qed.
Print Assumptions actual_seed_typed.
Print Assumptions actual_initial_memories_typed.
Print Assumptions actual_initialized_prefix128.
End CSRReplayInitial128Success.
