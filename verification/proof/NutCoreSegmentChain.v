From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Store.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition NutCoreSegmentSetup NutCoreSegmentCertificates NutCoreSegmentStart.
From NutProof.checkpoints Require Import NutCoreSegment000 NutCoreSegment000Frozen.
Definition nut_segment_finish fuel q := segment_finish nut_witness_choices FF.Initial [::]
 [::lo_module_0] nut_seg_memories Store.empty nut_seg_child fuel (decode_segment nut_segment_code q).
Lemma nut_segment_checkpoint_compose count q next v same :
 known_cache_agrees (idx_known q) (idx_cache q) ->
 nut_seg_advance nut_segment_code count q=Some next -> forall fuel,
 nut_segment_finish(count+fuel) q=nut_segment_finish fuel(rebuild_indexed next v same).
Proof. exact(indexed_checkpoint_compose _ _ _ _ _ _ _ _ count q next v same). Qed.
Local Opaque nut_seg_start nut_segment_original_000 nut_segment_view_000 nut_segment_code nut_seg_memories.
Theorem nut_segment_prefix_128 : forall fuel,
 nut_segment_finish(128+fuel) nut_seg_start = nut_segment_finish fuel nut_segment_frozen_000.
Proof.
 intros fuel. rewrite nut_segment_frozen_000_correct.
 exact(nut_segment_checkpoint_compose 128 nut_seg_start nut_segment_original_000
  nut_segment_view_000 (proj2 nut_segment_original_000_correct) nut_seg_start_cache
  (proj1 nut_segment_original_000_correct) fuel).
Qed.
From NutProof.checkpoints Require Import NutCoreSegment001 NutCoreSegment001Frozen.
Local Opaque nut_segment_checkpoint_000 nut_segment_original_001 nut_segment_view_001.
Theorem nut_segment_prefix_4224 : forall fuel,
 nut_segment_finish(4224+fuel) nut_seg_start = nut_segment_finish fuel nut_segment_frozen_001.
Proof.
 intros fuel.
 change(nut_segment_finish(128+(4096+fuel)) nut_seg_start=nut_segment_finish fuel nut_segment_frozen_001).
 rewrite nut_segment_prefix_128 nut_segment_frozen_000_correct nut_segment_frozen_001_correct.
 exact(nut_segment_checkpoint_compose 4096 nut_segment_checkpoint_000 nut_segment_original_001
  nut_segment_view_001 (proj2 nut_segment_original_001_correct) nut_segment_checkpoint_000_cache
  (proj1 nut_segment_original_001_correct) fuel).
Qed.
