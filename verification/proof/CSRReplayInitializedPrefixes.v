From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalExpr.
From NutProof Require NutCoreModel NutCoreExecutionWitness NutCoreSegmentSetup NutCoreSegmentStart NutCoreSegmentCertificates NutCoreInitializationSome FastLoEvaluation FastLoSegments KnownStoreWidths CSRReplayInitial128Success CSRReplayStaticSchedule CSRReplayStaticSegments CSRReplayStaticInitial128 CSRReplayIndexedSchedule CSRReplayIndexedInitial4096.
Module CSRReplayInitializedPrefixes.
Definition initialized_prefix count next := exists regs next_store,
 NutCoreSegmentSetup.nut_seg_initial_registers = Some (NutCoreSegmentStart.nut_seg_store_value,regs) /\
 FastLoSegments.segment_advance NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::]
 [::NutCoreModel.lo_module_0] NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child count
 (CSRReplayStaticSegments.CSRReplayStaticSegments.with_store
  CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule NutCoreSegmentStart.nut_seg_store_value [::]) =
 Some (CSRReplayStaticSegments.CSRReplayStaticSegments.with_store next next_store [::]) /\
 KnownStoreWidths.KnownStoreWidths.typed_known
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types next)
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known next) next_store.
Lemma actual_seed_cache : FastLoEvaluation.known_cache_agrees
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule)
 (CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_cache CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule).
Proof. exact (FastLoEvaluation.build_known_cache_correct CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known). Qed.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Theorem checked_prefix_initialized count next :
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule count
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule = Some next -> initialized_prefix count next.
Proof.
 move=>Prefix.
 have [regs Initialized]:=NutCoreInitializationSome.nut_seg_actual_initialization_start_store.
 have Cache:=actual_seed_cache.
 have [next_store [Run Typed]]:=CSRReplayStaticSegments.CSRReplayStaticSegments.checked_prefix_success
  NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::] [::NutCoreModel.lo_module_0]
  NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child count
  CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule next NutCoreSegmentStart.nut_seg_store_value [::]
  CSRReplayInitial128Success.CSRReplayInitial128Success.actual_seed_pending Cache Prefix
  NutCoreExecutionWitness.nut_witness_choices_well_formed
  CSRReplayInitial128Success.CSRReplayInitial128Success.actual_seed_typed
  CSRReplayInitial128Success.CSRReplayInitial128Success.actual_initial_memories_typed.
 exists regs,next_store. split; first exact Initialized. split; [exact Run|exact Typed].
Qed.
Corollary actual_initialized_prefix4096 : exists next,
 initialized_prefix 4096 (CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.decode NutCoreSegmentCertificates.nut_segment_code next).
Proof.
 have [next Prefix]:=CSRReplayIndexedInitial4096.CSRReplayIndexedInitial4096.actual_prefix4096_exists.
 exists next. exact (checked_prefix_initialized 4096 _ Prefix).
Qed.
Print Assumptions checked_prefix_initialized.
Print Assumptions actual_initialized_prefix4096.
End CSRReplayInitializedPrefixes.
