From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition PairedLoSegments NutCoreSegmentSetup NutCoreSegmentCertificates.
From NutProof.checkpoints Require Import NutCoreSegment001Frozen.
Definition nut_segment_step_002 := nut_seg_advance nut_segment_code 512 nut_segment_frozen_001.
Definition nut_segment_fast_step_002 := paired_advance nut_witness_choices FF.Initial [::]
 [::lo_module_0] nut_seg_memories Store.empty nut_seg_child nut_segment_code 512 nut_segment_frozen_001.
Lemma nut_segment_fast_step_002_correct : nut_segment_fast_step_002=nut_segment_step_002.
Proof. exact(paired_advance_correct _ _ _ _ _ _ _ _ _ _). Qed.
Time Definition nut_segment_data_002 := Eval vm_compute in option_map view_of nut_segment_fast_step_002.
Lemma nut_segment_data_002_correct : option_map view_of nut_segment_fast_step_002=nut_segment_data_002.
Proof. Time vm_compute. reflexivity. Qed.
Definition nut_segment_view_002 := match nut_segment_data_002 with Some v=>v | None=>view_of nut_segment_frozen_001 end.
Lemma nut_segment_data_002_some : nut_segment_data_002=Some nut_segment_view_002.
Proof. reflexivity. Qed.
Definition nut_segment_original_002 := option_segment nut_segment_frozen_001 nut_segment_fast_step_002.
Lemma nut_segment_original_002_correct : nut_segment_step_002=Some nut_segment_original_002 /\
 view_of nut_segment_original_002=nut_segment_view_002.
Proof.
 have Both : nut_segment_fast_step_002=Some nut_segment_original_002 /\ view_of nut_segment_original_002=nut_segment_view_002.
 { apply successful_view. rewrite nut_segment_data_002_correct. exact nut_segment_data_002_some. }
 split; [rewrite -nut_segment_fast_step_002_correct; exact(proj1 Both)|exact(proj2 Both)].
Qed.
Definition nut_segment_checkpoint_002 := rebuild_indexed nut_segment_original_002
 nut_segment_view_002 (proj2 nut_segment_original_002_correct).
Definition frozen_store_bst_002 := indexed_store_bst nut_segment_original_002 nut_segment_view_002
 (proj2 nut_segment_original_002_correct).
Definition frozen_types_bst_002 := indexed_types_bst nut_segment_original_002 nut_segment_view_002
 (proj2 nut_segment_original_002_correct).
Definition nut_segment_frozen_002 := IndexedSegment
 (view_todo nut_segment_view_002) (view_known nut_segment_view_002)
 (key_set(view_known nut_segment_view_002))
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_002) frozen_store_bst_002)
 (@VM.Bst fgtyp (view_types nut_segment_view_002) frozen_types_bst_002)
 (view_children nut_segment_view_002).
Lemma nut_segment_frozen_002_correct : nut_segment_frozen_002=nut_segment_checkpoint_002.
Proof. reflexivity. Qed.
Opaque frozen_store_bst_002 frozen_types_bst_002.
Lemma nut_segment_frozen_002_cache : known_cache_agrees
 (idx_known nut_segment_frozen_002) (idx_cache nut_segment_frozen_002).
Proof. exact(build_known_cache_correct(view_known nut_segment_view_002)). Qed.
