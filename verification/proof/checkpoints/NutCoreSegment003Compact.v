From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints MapCheckpoints SetCheckpoints ProofSeals.
From NutProof.checkpoints Require Import NutCoreSegment003 NutCoreSegment003Lists NutCoreSegment003Trees.
Definition compact_cache_data_003 := Eval vm_compute in VS.MSet.this(key_set checkpoint_known_003).
Lemma compact_cache_value_003_correct : VS.MSet.this(key_set checkpoint_known_003)=compact_cache_data_003.
Proof. vm_compute. reflexivity. Qed.
Lemma compact_store_raw_003_correct : Store.M.this(idx_store nut_segment_checkpoint_003)=checkpoint_store_003.
Proof. change(view_store nut_segment_view_003=checkpoint_store_003). exact checkpoint_store_003_correct. Qed.
Lemma compact_types_raw_003_correct : VM.this(idx_types nut_segment_checkpoint_003)=checkpoint_types_003.
Proof. change(view_types nut_segment_view_003=checkpoint_types_003). exact checkpoint_types_003_correct. Qed.
Lemma compact_cache_raw_003_correct : VS.MSet.this(idx_cache nut_segment_checkpoint_003)=compact_cache_data_003.
Proof.
 change(VS.MSet.this(key_set(view_known nut_segment_view_003))=compact_cache_data_003).
 exact(Logic.eq_trans (f_equal(fun ids=>VS.MSet.this(key_set ids)) checkpoint_known_003_correct) compact_cache_value_003_correct).
Qed.
Definition compact_store_source_proof_003 := eq_rect _ (@Store.M.Raw.bst BValueType.t)
 (Store.M.is_bst(idx_store nut_segment_checkpoint_003)) _ compact_store_raw_003_correct.
Definition compact_types_source_proof_003 := eq_rect _ (@VM.Raw.bst fgtyp)
 (VM.is_bst(idx_types nut_segment_checkpoint_003)) _ compact_types_raw_003_correct.
Definition compact_cache_source_proof_003 := eq_rect _ VS.MSet.Raw.Ok
 (VS.MSet.is_ok(idx_cache nut_segment_checkpoint_003)) _ compact_cache_raw_003_correct.
Lemma compact_store_seal_003 : {p:Store.M.Raw.bst checkpoint_store_003 | p=compact_store_source_proof_003}.
Proof. exact(proof_seal _ _). Qed.
Lemma compact_types_seal_003 : {p:VM.Raw.bst checkpoint_types_003 | p=compact_types_source_proof_003}.
Proof. exact(proof_seal _ _). Qed.
Lemma compact_cache_seal_003 : {p:VS.MSet.Raw.Ok compact_cache_data_003 | p=compact_cache_source_proof_003}.
Proof. exact(proof_seal _ _). Qed.
Definition nut_segment_compact_003 := IndexedSegment checkpoint_todo_003 checkpoint_known_003
 (@VS.MSet.Mkt compact_cache_data_003 (proj1_sig compact_cache_seal_003))
 (@Store.M.Bst BValueType.t checkpoint_store_003 (proj1_sig compact_store_seal_003))
 (@VM.Bst fgtyp checkpoint_types_003 (proj1_sig compact_types_seal_003)) checkpoint_children_003.
Lemma indexed_segment_eta (q:indexed_segment) : IndexedSegment(idx_todo q)(idx_known q)
 (idx_cache q)(idx_store q)(idx_types q)(idx_children q)=q.
Proof. destruct q. reflexivity. Qed.
Lemma nut_segment_compact_003_correct : nut_segment_compact_003=nut_segment_checkpoint_003.
Proof.
 have Store : @Store.M.Bst BValueType.t checkpoint_store_003 (proj1_sig compact_store_seal_003)=idx_store nut_segment_checkpoint_003.
 { rewrite(proj2_sig compact_store_seal_003). exact(store_repack_equal _ _ compact_store_raw_003_correct). }
 have Types : @VM.Bst fgtyp checkpoint_types_003 (proj1_sig compact_types_seal_003)=idx_types nut_segment_checkpoint_003.
 { rewrite(proj2_sig compact_types_seal_003). exact(types_repack_equal _ _ compact_types_raw_003_correct). }
 have Cache : @VS.MSet.Mkt compact_cache_data_003 (proj1_sig compact_cache_seal_003)=idx_cache nut_segment_checkpoint_003.
 { rewrite(proj2_sig compact_cache_seal_003). exact(set_repack_equal _ _ compact_cache_raw_003_correct). }
 unfold nut_segment_compact_003. rewrite Store Types Cache.
 rewrite -checkpoint_todo_003_correct -checkpoint_known_003_correct -checkpoint_children_003_correct.
 change(IndexedSegment(idx_todo nut_segment_checkpoint_003)(idx_known nut_segment_checkpoint_003)
  (idx_cache nut_segment_checkpoint_003)(idx_store nut_segment_checkpoint_003)
  (idx_types nut_segment_checkpoint_003)(idx_children nut_segment_checkpoint_003)=nut_segment_checkpoint_003).
 exact(indexed_segment_eta nut_segment_checkpoint_003).
Qed.
Lemma nut_segment_compact_003_cache : known_cache_agrees
 (idx_known nut_segment_compact_003)(idx_cache nut_segment_compact_003).
Proof. rewrite nut_segment_compact_003_correct. exact(rebuilt_cache _ _ _). Qed.
Print Assumptions nut_segment_compact_003_correct.
