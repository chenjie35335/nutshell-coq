From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import FastLoEvaluation FastLoSegments IndexedCheckpoints NutCoreSegmentSetup NutCoreSegmentCertificates NutCoreSegmentStart.
Definition nut_segment_step_000 := nut_seg_advance nut_segment_code 128 nut_seg_start.
Time Definition nut_segment_data_000 := Eval vm_compute in option_map view_of nut_segment_step_000.
Lemma nut_segment_data_000_correct : option_map view_of nut_segment_step_000=nut_segment_data_000.
Proof. Time vm_compute. reflexivity. Qed.
Definition nut_segment_view_000 := match nut_segment_data_000 with Some v=>v | None=>view_of nut_seg_start end.
Lemma nut_segment_data_000_some : nut_segment_data_000=Some nut_segment_view_000.
Proof. reflexivity. Qed.
Definition nut_segment_original_000 := option_segment nut_seg_start nut_segment_step_000.
Lemma nut_segment_original_000_correct :
 nut_segment_step_000=Some nut_segment_original_000 /\
 view_of nut_segment_original_000=nut_segment_view_000.
Proof.
 apply successful_view. rewrite nut_segment_data_000_correct.
 exact nut_segment_data_000_some.
Qed.
Definition nut_segment_checkpoint_000 := rebuild_indexed nut_segment_original_000
 nut_segment_view_000 (proj2 nut_segment_original_000_correct).
Lemma nut_segment_checkpoint_000_cache : known_cache_agrees
 (idx_known nut_segment_checkpoint_000) (idx_cache nut_segment_checkpoint_000).
Proof. exact(rebuilt_cache _ _ _). Qed.
