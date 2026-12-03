From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition NutCoreSegmentChain.
From NutProof.checkpoints Require Import NutCoreSegment001Frozen NutCoreSegment002 NutCoreSegment002Lists NutCoreSegment002Trees.
Lemma indexed_view_fields v todo known store types children :
 view_todo v=todo -> view_known v=known -> view_store v=store ->
 view_types v=types -> view_children v=children ->
 v=IndexedView todo known store types children.
Proof. intros A B C D E. rewrite -A -B -C -D -E. destruct v. reflexivity. Qed.
Definition buffered_view_002 := IndexedView checkpoint_todo_002 checkpoint_known_002
 checkpoint_store_002 checkpoint_types_002 checkpoint_children_002.
Lemma buffered_view_002_correct : nut_segment_view_002=buffered_view_002.
Proof.
 exact(indexed_view_fields _ _ _ _ _ _ checkpoint_todo_002_correct checkpoint_known_002_correct
  checkpoint_store_002_correct checkpoint_types_002_correct checkpoint_children_002_correct).
Qed.
(* This opaque DATA witness is essential: VM ignores the Opaque hint on a
   transparent Definition, but cannot unfold a Qed sigma. The whole prior
   execution is confined to this checked witness's proof body. *)
Lemma buffered_witness_002 : {q:indexed_segment |
 nut_segment_step_002=Some q /\ view_of q=buffered_view_002}.
Proof.
 exists nut_segment_original_002. split.
 - exact(proj1 nut_segment_original_002_correct).
 - exact(Logic.eq_trans (proj2 nut_segment_original_002_correct) buffered_view_002_correct).
Qed.
Definition buffered_original_002 := proj1_sig buffered_witness_002.
Lemma buffered_original_002_correct : nut_segment_step_002=Some buffered_original_002 /\
 view_of buffered_original_002=buffered_view_002.
Proof. exact(proj2_sig buffered_witness_002). Qed.
Definition nut_segment_buffered_002 := rebuild_indexed buffered_original_002
 buffered_view_002 (proj2 buffered_original_002_correct).
Lemma nut_segment_buffered_002_cache : known_cache_agrees
 (idx_known nut_segment_buffered_002)(idx_cache nut_segment_buffered_002).
Proof. exact(rebuilt_cache _ _ _). Qed.
Local Opaque nut_segment_buffered_002 buffered_original_002 buffered_view_002
 NutCoreSegmentStart.nut_seg_start NutCoreSegmentCertificates.nut_segment_code
 NutCoreSegmentSetup.nut_seg_memories nut_segment_frozen_001.
Theorem nut_segment_prefix_4736 : forall fuel,
 nut_segment_finish(4736+fuel) NutCoreSegmentStart.nut_seg_start =
 nut_segment_finish fuel nut_segment_buffered_002.
Proof.
 intros fuel.
 change(nut_segment_finish(4224+(512+fuel)) NutCoreSegmentStart.nut_seg_start=nut_segment_finish fuel nut_segment_buffered_002).
 rewrite nut_segment_prefix_4224.
 exact(nut_segment_checkpoint_compose 512 nut_segment_frozen_001 buffered_original_002
  buffered_view_002 (proj2 buffered_original_002_correct) nut_segment_frozen_001_cache
  (proj1 buffered_original_002_correct) fuel).
Qed.
Print Assumptions nut_segment_prefix_4736.
