From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints MapCheckpoints SetCheckpoints ProofSeals.
From NutProof.checkpoints Require Import NutCoreSegment002 NutCoreSegment002Lists NutCoreSegment002Trees.
Definition compact_cache_data_002 := Eval vm_compute in VS.MSet.this(key_set checkpoint_known_002).
Lemma compact_cache_value_002_correct : VS.MSet.this(key_set checkpoint_known_002)=compact_cache_data_002.
Proof. vm_compute. reflexivity. Qed.
Lemma compact_store_raw_002_correct : Store.M.this(idx_store nut_segment_checkpoint_002)=checkpoint_store_002.
Proof. change(view_store nut_segment_view_002=checkpoint_store_002). exact checkpoint_store_002_correct. Qed.
Lemma compact_types_raw_002_correct : VM.this(idx_types nut_segment_checkpoint_002)=checkpoint_types_002.
Proof. change(view_types nut_segment_view_002=checkpoint_types_002). exact checkpoint_types_002_correct. Qed.
Lemma compact_cache_raw_002_correct : VS.MSet.this(idx_cache nut_segment_checkpoint_002)=compact_cache_data_002.
Proof.
 change(VS.MSet.this(key_set(view_known nut_segment_view_002))=compact_cache_data_002).
 exact(Logic.eq_trans (f_equal(fun ids=>VS.MSet.this(key_set ids)) checkpoint_known_002_correct) compact_cache_value_002_correct).
Qed.
Definition compact_store_source_proof_002 := eq_rect _ (@Store.M.Raw.bst BValueType.t)
 (Store.M.is_bst(idx_store nut_segment_checkpoint_002)) _ compact_store_raw_002_correct.
Definition compact_types_source_proof_002 := eq_rect _ (@VM.Raw.bst fgtyp)
 (VM.is_bst(idx_types nut_segment_checkpoint_002)) _ compact_types_raw_002_correct.
Definition compact_cache_source_proof_002 := eq_rect _ VS.MSet.Raw.Ok
 (VS.MSet.is_ok(idx_cache nut_segment_checkpoint_002)) _ compact_cache_raw_002_correct.
Lemma compact_store_seal_002 : {p:Store.M.Raw.bst checkpoint_store_002 | p=compact_store_source_proof_002}.
Proof. exact(proof_seal _ _). Qed.
Lemma compact_types_seal_002 : {p:VM.Raw.bst checkpoint_types_002 | p=compact_types_source_proof_002}.
Proof. exact(proof_seal _ _). Qed.
Lemma compact_cache_seal_002 : {p:VS.MSet.Raw.Ok compact_cache_data_002 | p=compact_cache_source_proof_002}.
Proof. exact(proof_seal _ _). Qed.
Definition nut_segment_compact_002 := IndexedSegment checkpoint_todo_002 checkpoint_known_002
 (@VS.MSet.Mkt compact_cache_data_002 (proj1_sig compact_cache_seal_002))
 (@Store.M.Bst BValueType.t checkpoint_store_002 (proj1_sig compact_store_seal_002))
 (@VM.Bst fgtyp checkpoint_types_002 (proj1_sig compact_types_seal_002)) checkpoint_children_002.
Lemma indexed_segment_eta (q:indexed_segment) : IndexedSegment(idx_todo q)(idx_known q)
 (idx_cache q)(idx_store q)(idx_types q)(idx_children q)=q.
Proof. destruct q. reflexivity. Qed.
Lemma nut_segment_compact_002_correct : nut_segment_compact_002=nut_segment_checkpoint_002.
Proof.
 have Store : @Store.M.Bst BValueType.t checkpoint_store_002 (proj1_sig compact_store_seal_002)=idx_store nut_segment_checkpoint_002.
 { rewrite(proj2_sig compact_store_seal_002). exact(store_repack_equal _ _ compact_store_raw_002_correct). }
 have Types : @VM.Bst fgtyp checkpoint_types_002 (proj1_sig compact_types_seal_002)=idx_types nut_segment_checkpoint_002.
 { rewrite(proj2_sig compact_types_seal_002). exact(types_repack_equal _ _ compact_types_raw_002_correct). }
 have Cache : @VS.MSet.Mkt compact_cache_data_002 (proj1_sig compact_cache_seal_002)=idx_cache nut_segment_checkpoint_002.
 { rewrite(proj2_sig compact_cache_seal_002). exact(set_repack_equal _ _ compact_cache_raw_002_correct). }
 unfold nut_segment_compact_002. rewrite Store Types Cache.
 rewrite -checkpoint_todo_002_correct -checkpoint_known_002_correct -checkpoint_children_002_correct.
 change(IndexedSegment(idx_todo nut_segment_checkpoint_002)(idx_known nut_segment_checkpoint_002)
  (idx_cache nut_segment_checkpoint_002)(idx_store nut_segment_checkpoint_002)
  (idx_types nut_segment_checkpoint_002)(idx_children nut_segment_checkpoint_002)=nut_segment_checkpoint_002).
 exact(indexed_segment_eta nut_segment_checkpoint_002).
Qed.
Lemma nut_segment_compact_002_cache : known_cache_agrees
 (idx_known nut_segment_compact_002)(idx_cache nut_segment_compact_002).
Proof. rewrite nut_segment_compact_002_correct. exact(rebuilt_cache _ _ _). Qed.
Print Assumptions nut_segment_compact_002_correct.
