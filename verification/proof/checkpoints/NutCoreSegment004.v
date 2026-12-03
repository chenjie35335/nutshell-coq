From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition PairedLoSegments NutCoreSegmentSetup NutCoreSegmentCertificates.
From NutProof.checkpoints Require Import NutCoreSegment003Compact.
Definition nut_segment_step_004 := nut_seg_advance nut_segment_code 4096 nut_segment_compact_003.
Definition nut_segment_fast_step_004 := paired_advance nut_witness_choices FF.Initial [::]
 [::lo_module_0] nut_seg_memories Store.empty nut_seg_child nut_segment_code 4096 nut_segment_compact_003.
Lemma nut_segment_fast_step_004_correct : nut_segment_fast_step_004=nut_segment_step_004.
Proof. exact(paired_advance_correct _ _ _ _ _ _ _ _ _ _). Qed.
Time Definition nut_segment_data_004 := Eval vm_compute in option_map view_of nut_segment_fast_step_004.
Lemma nut_segment_data_004_correct : option_map view_of nut_segment_fast_step_004=nut_segment_data_004.
Proof. Time vm_compute. reflexivity. Qed.
Definition nut_segment_view_004 := match nut_segment_data_004 with Some v=>v | None=>view_of nut_segment_compact_003 end.
Lemma nut_segment_data_004_some : nut_segment_data_004=Some nut_segment_view_004.
Proof. reflexivity. Qed.
Definition nut_segment_original_004 := option_segment nut_segment_compact_003 nut_segment_fast_step_004.
Lemma nut_segment_original_004_correct : nut_segment_step_004=Some nut_segment_original_004 /\
 view_of nut_segment_original_004=nut_segment_view_004.
Proof.
 have Both : nut_segment_fast_step_004=Some nut_segment_original_004 /\ view_of nut_segment_original_004=nut_segment_view_004.
 { apply successful_view. rewrite nut_segment_data_004_correct. exact nut_segment_data_004_some. }
 split; [rewrite -nut_segment_fast_step_004_correct; exact(proj1 Both)|exact(proj2 Both)].
Qed.
Definition nut_segment_checkpoint_004 := rebuild_indexed nut_segment_original_004
 nut_segment_view_004 (proj2 nut_segment_original_004_correct).
Definition frozen_store_bst_004 := indexed_store_bst nut_segment_original_004 nut_segment_view_004
 (proj2 nut_segment_original_004_correct).
Definition frozen_types_bst_004 := indexed_types_bst nut_segment_original_004 nut_segment_view_004
 (proj2 nut_segment_original_004_correct).
Definition nut_segment_frozen_004 := IndexedSegment
 (view_todo nut_segment_view_004) (view_known nut_segment_view_004)
 (key_set(view_known nut_segment_view_004))
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_004) frozen_store_bst_004)
 (@VM.Bst fgtyp (view_types nut_segment_view_004) frozen_types_bst_004)
 (view_children nut_segment_view_004).
Lemma nut_segment_frozen_004_correct : nut_segment_frozen_004=nut_segment_checkpoint_004.
Proof. reflexivity. Qed.
Opaque frozen_store_bst_004 frozen_types_bst_004.
Lemma nut_segment_frozen_004_cache : known_cache_agrees
 (idx_known nut_segment_frozen_004) (idx_cache nut_segment_frozen_004).
Proof. exact(build_known_cache_correct(view_known nut_segment_view_004)). Qed.
