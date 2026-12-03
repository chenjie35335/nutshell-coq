From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints SetCheckpoints.
From NutProof.checkpoints Require Import NutCoreSegment001 NutCoreSegment001Frozen.
Time Definition frozen_cache_data_001 := Eval vm_compute in
 VS.MSet.this(key_set(view_known nut_segment_view_001)).
Lemma frozen_cache_data_001_correct : VS.MSet.this(key_set(view_known nut_segment_view_001))=frozen_cache_data_001.
Proof. Time vm_compute. reflexivity. Qed.
Definition frozen_cache_ok_001 :=
 eq_rect _ VS.MSet.Raw.Ok
  (VS.MSet.is_ok(key_set(view_known nut_segment_view_001))) _ frozen_cache_data_001_correct.
Definition nut_segment_cached_001 := IndexedSegment
 (view_todo nut_segment_view_001) (view_known nut_segment_view_001)
 (@VS.MSet.Mkt frozen_cache_data_001 frozen_cache_ok_001)
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_001) frozen_store_bst_001)
 (@VM.Bst fgtyp (view_types nut_segment_view_001) frozen_types_bst_001)
 (view_children nut_segment_view_001).
Lemma nut_segment_cached_001_correct : nut_segment_cached_001=nut_segment_frozen_001.
Proof.
 have Cache : @VS.MSet.Mkt frozen_cache_data_001 frozen_cache_ok_001=key_set(view_known nut_segment_view_001).
 { exact(set_repack_equal (key_set(view_known nut_segment_view_001)) frozen_cache_data_001 frozen_cache_data_001_correct). }
 unfold nut_segment_cached_001,nut_segment_frozen_001.
 rewrite Cache. reflexivity.
Qed.
Opaque frozen_cache_ok_001.
Lemma nut_segment_cached_001_cache : known_cache_agrees
 (idx_known nut_segment_cached_001) (idx_cache nut_segment_cached_001).
Proof. rewrite nut_segment_cached_001_correct. exact nut_segment_frozen_001_cache. Qed.
