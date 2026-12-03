From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition PairedLoSegments NutCoreSegmentSetup NutCoreSegmentCertificates.
From NutProof.checkpoints Require Import NutCoreSegment002Compact.
Definition nut_segment_step_003 := nut_seg_advance nut_segment_code 512 nut_segment_compact_002.
Definition nut_segment_fast_step_003 := paired_advance nut_witness_choices FF.Initial [::]
 [::lo_module_0] nut_seg_memories Store.empty nut_seg_child nut_segment_code 512 nut_segment_compact_002.
Lemma nut_segment_fast_step_003_correct : nut_segment_fast_step_003=nut_segment_step_003.
Proof. exact(paired_advance_correct _ _ _ _ _ _ _ _ _ _). Qed.
Time Definition nut_segment_data_003 := Eval vm_compute in option_map view_of nut_segment_fast_step_003.
Lemma nut_segment_data_003_correct : option_map view_of nut_segment_fast_step_003=nut_segment_data_003.
Proof. Time vm_compute. reflexivity. Qed.
Definition nut_segment_view_003 := match nut_segment_data_003 with Some v=>v | None=>view_of nut_segment_compact_002 end.
Lemma nut_segment_data_003_some : nut_segment_data_003=Some nut_segment_view_003.
Proof. reflexivity. Qed.
Definition nut_segment_original_003 := option_segment nut_segment_compact_002 nut_segment_fast_step_003.
Lemma nut_segment_original_003_correct : nut_segment_step_003=Some nut_segment_original_003 /\
 view_of nut_segment_original_003=nut_segment_view_003.
Proof.
 have Both : nut_segment_fast_step_003=Some nut_segment_original_003 /\ view_of nut_segment_original_003=nut_segment_view_003.
 { apply successful_view. rewrite nut_segment_data_003_correct. exact nut_segment_data_003_some. }
 split; [rewrite -nut_segment_fast_step_003_correct; exact(proj1 Both)|exact(proj2 Both)].
Qed.
Definition nut_segment_checkpoint_003 := rebuild_indexed nut_segment_original_003
 nut_segment_view_003 (proj2 nut_segment_original_003_correct).
Definition frozen_store_bst_003 := indexed_store_bst nut_segment_original_003 nut_segment_view_003
 (proj2 nut_segment_original_003_correct).
Definition frozen_types_bst_003 := indexed_types_bst nut_segment_original_003 nut_segment_view_003
 (proj2 nut_segment_original_003_correct).
Definition nut_segment_frozen_003 := IndexedSegment
 (view_todo nut_segment_view_003) (view_known nut_segment_view_003)
 (key_set(view_known nut_segment_view_003))
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_003) frozen_store_bst_003)
 (@VM.Bst fgtyp (view_types nut_segment_view_003) frozen_types_bst_003)
 (view_children nut_segment_view_003).
Lemma nut_segment_frozen_003_correct : nut_segment_frozen_003=nut_segment_checkpoint_003.
Proof. reflexivity. Qed.
Opaque frozen_store_bst_003 frozen_types_bst_003.
Lemma nut_segment_frozen_003_cache : known_cache_agrees
 (idx_known nut_segment_frozen_003) (idx_cache nut_segment_frozen_003).
Proof. exact(build_known_cache_correct(view_known nut_segment_view_003)). Qed.
