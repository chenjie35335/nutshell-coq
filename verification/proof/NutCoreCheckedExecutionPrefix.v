From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import FastLoEvaluation FastLoSegments IndexedCheckpoints NutCoreSegmentChain NutCoreSegmentStart NutCoreSegmentSetup NutCoreSegmentCertificates.
From NutProof.checkpoints Require Import NutCoreSegment001Frozen.
Local Opaque nut_seg_start nut_segment_code nut_seg_memories nut_segment_frozen_001.
From NutProof.checkpoints Require Import NutCoreSegment002 NutCoreSegment002Compact.
Local Opaque nut_segment_frozen_001 nut_segment_original_002 nut_segment_view_002.
Theorem nut_checked_prefix_4736 : forall fuel, nut_segment_finish(4736+fuel) nut_seg_start=nut_segment_finish fuel nut_segment_compact_002.
Proof.
 intros fuel.
 change(nut_segment_finish(4224+(512+fuel)) nut_seg_start=nut_segment_finish fuel nut_segment_compact_002).
 rewrite nut_segment_prefix_4224 nut_segment_compact_002_correct.
 exact(nut_segment_checkpoint_compose 512 nut_segment_frozen_001 nut_segment_original_002 nut_segment_view_002
  (proj2 nut_segment_original_002_correct) nut_segment_frozen_001_cache (proj1 nut_segment_original_002_correct) fuel).
Qed.
From NutProof.checkpoints Require Import NutCoreSegment003 NutCoreSegment003Compact.
Local Opaque nut_segment_compact_002 nut_segment_original_003 nut_segment_view_003.
Theorem nut_checked_prefix_5248 : forall fuel, nut_segment_finish(5248+fuel) nut_seg_start=nut_segment_finish fuel nut_segment_compact_003.
Proof.
 intros fuel.
 change(nut_segment_finish(4736+(512+fuel)) nut_seg_start=nut_segment_finish fuel nut_segment_compact_003).
 rewrite nut_checked_prefix_4736 nut_segment_compact_003_correct.
 exact(nut_segment_checkpoint_compose 512 nut_segment_compact_002 nut_segment_original_003 nut_segment_view_003
  (proj2 nut_segment_original_003_correct) nut_segment_compact_002_cache (proj1 nut_segment_original_003_correct) fuel).
Qed.
Print Assumptions nut_checked_prefix_5248.
