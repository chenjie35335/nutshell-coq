From Coq Require Import List ZArith.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition.
From NutProof.checkpoints Require Import NutCoreSegment000.
Definition frozen_store_bst_000 := indexed_store_bst nut_segment_original_000 nut_segment_view_000
 (proj2 nut_segment_original_000_correct).
Definition frozen_types_bst_000 := indexed_types_bst nut_segment_original_000 nut_segment_view_000
 (proj2 nut_segment_original_000_correct).
Definition nut_segment_frozen_000 := IndexedSegment
 (view_todo nut_segment_view_000) (view_known nut_segment_view_000)
 (key_set (view_known nut_segment_view_000))
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_000) frozen_store_bst_000)
 (@VM.Bst fgtyp (view_types nut_segment_view_000) frozen_types_bst_000)
 (view_children nut_segment_view_000).
Lemma nut_segment_frozen_000_correct : nut_segment_frozen_000=nut_segment_checkpoint_000.
Proof. reflexivity. Qed.
Opaque frozen_store_bst_000 frozen_types_bst_000.
Lemma nut_segment_frozen_000_cache : known_cache_agrees
 (idx_known nut_segment_frozen_000) (idx_cache nut_segment_frozen_000).
Proof. exact(build_known_cache_correct (view_known nut_segment_view_000)). Qed.
