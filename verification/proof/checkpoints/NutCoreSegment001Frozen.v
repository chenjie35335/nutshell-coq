From Coq Require Import List ZArith.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition.
From NutProof.checkpoints Require Import NutCoreSegment001.
Definition frozen_store_bst_001 := indexed_store_bst nut_segment_original_001 nut_segment_view_001
 (proj2 nut_segment_original_001_correct).
Definition frozen_types_bst_001 := indexed_types_bst nut_segment_original_001 nut_segment_view_001
 (proj2 nut_segment_original_001_correct).
Definition nut_segment_frozen_001 := IndexedSegment
 (view_todo nut_segment_view_001) (view_known nut_segment_view_001)
 (key_set (view_known nut_segment_view_001))
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_001) frozen_store_bst_001)
 (@VM.Bst fgtyp (view_types nut_segment_view_001) frozen_types_bst_001)
 (view_children nut_segment_view_001).
Lemma nut_segment_frozen_001_correct : nut_segment_frozen_001=nut_segment_checkpoint_001.
Proof. reflexivity. Qed.
Opaque frozen_store_bst_001 frozen_types_bst_001.
Lemma nut_segment_frozen_001_cache : known_cache_agrees
 (idx_known nut_segment_frozen_001) (idx_cache nut_segment_frozen_001).
Proof. exact(build_known_cache_correct (view_known nut_segment_view_001)). Qed.
