From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import FastLoSegments.
From NutProof.checkpoints Require Import NutCoreSegment000Frozen.
Lemma nut_segment_remaining_after_128 : size(idx_todo nut_segment_frozen_000)=57462%nat.
Proof. Time vm_compute. reflexivity. Qed.
