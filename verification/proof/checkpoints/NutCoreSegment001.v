From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import FastLoEvaluation FastLoSegments IndexedCheckpoints NutCoreSegmentSetup NutCoreSegmentCertificates NutCoreSegmentStart.
From NutProof.checkpoints Require Import NutCoreSegment000.
Definition nut_segment_step_001 := nut_seg_advance nut_segment_code 4096 nut_segment_checkpoint_000.
Time Definition nut_segment_data_001 := Eval vm_compute in option_map view_of nut_segment_step_001.
Lemma nut_segment_data_001_correct : option_map view_of nut_segment_step_001=nut_segment_data_001.
Proof. Time vm_compute. reflexivity. Qed.
Definition nut_segment_view_001 := match nut_segment_data_001 with Some v=>v | None=>view_of nut_segment_checkpoint_000 end.
Lemma nut_segment_data_001_some : nut_segment_data_001=Some nut_segment_view_001.
Proof. reflexivity. Qed.
Definition nut_segment_original_001 := option_segment nut_segment_checkpoint_000 nut_segment_step_001.
Lemma nut_segment_original_001_correct :
 nut_segment_step_001=Some nut_segment_original_001 /\
 view_of nut_segment_original_001=nut_segment_view_001.
Proof.
 apply successful_view. rewrite nut_segment_data_001_correct.
 exact nut_segment_data_001_some.
Qed.
Definition nut_segment_checkpoint_001 := rebuild_indexed nut_segment_original_001
 nut_segment_view_001 (proj2 nut_segment_original_001_correct).
Lemma nut_segment_checkpoint_001_cache : known_cache_agrees
 (idx_known nut_segment_checkpoint_001) (idx_cache nut_segment_checkpoint_001).
Proof. exact(rebuilt_cache _ _ _). Qed.
