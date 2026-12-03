From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition SetCheckpoints ProofSeals.
From NutProof.checkpoints Require Import NutCoreSegment002.
Lemma sealed_store_witness_002 : {p : Store.M.Raw.bst(view_store nut_segment_view_002) |
 p=indexed_store_bst nut_segment_original_002 nut_segment_view_002 (proj2 nut_segment_original_002_correct)}.
Proof. exact(proof_seal _ _). Qed.
Lemma sealed_types_witness_002 : {p : VM.Raw.bst(view_types nut_segment_view_002) |
 p=indexed_types_bst nut_segment_original_002 nut_segment_view_002 (proj2 nut_segment_original_002_correct)}.
Proof. exact(proof_seal _ _). Qed.
Time Definition sealed_cache_data_002 := Eval vm_compute in VS.MSet.this(key_set(view_known nut_segment_view_002)).
Lemma sealed_cache_data_002_correct : VS.MSet.this(key_set(view_known nut_segment_view_002))=sealed_cache_data_002.
Proof. Time vm_compute. reflexivity. Qed.
Definition sealed_cache_original_proof_002 := eq_rect _ VS.MSet.Raw.Ok
 (VS.MSet.is_ok(key_set(view_known nut_segment_view_002))) _ sealed_cache_data_002_correct.
Lemma sealed_cache_witness_002 : {p : VS.MSet.Raw.Ok sealed_cache_data_002 | p=sealed_cache_original_proof_002}.
Proof. exact(proof_seal _ _). Qed.
Definition nut_segment_sealed_002 := IndexedSegment
 (view_todo nut_segment_view_002) (view_known nut_segment_view_002)
 (@VS.MSet.Mkt sealed_cache_data_002 (proj1_sig sealed_cache_witness_002))
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_002) (proj1_sig sealed_store_witness_002))
 (@VM.Bst fgtyp (view_types nut_segment_view_002) (proj1_sig sealed_types_witness_002))
 (view_children nut_segment_view_002).
Lemma nut_segment_sealed_002_correct : nut_segment_sealed_002=nut_segment_checkpoint_002.
Proof.
 have Cache : @VS.MSet.Mkt sealed_cache_data_002 (proj1_sig sealed_cache_witness_002)=key_set(view_known nut_segment_view_002).
 { rewrite (proj2_sig sealed_cache_witness_002).
   exact(set_repack_equal (key_set(view_known nut_segment_view_002)) sealed_cache_data_002 sealed_cache_data_002_correct). }
 unfold nut_segment_sealed_002.
 rewrite Cache (proj2_sig sealed_store_witness_002) (proj2_sig sealed_types_witness_002).
 reflexivity.
Qed.
Lemma nut_segment_sealed_002_cache : known_cache_agrees
 (idx_known nut_segment_sealed_002) (idx_cache nut_segment_sealed_002).
Proof. rewrite nut_segment_sealed_002_correct. exact(rebuilt_cache _ _ _). Qed.
