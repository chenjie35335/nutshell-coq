From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import FastLoSegments.
From NutProof.checkpoints Require Import NutCoreSegment002Compact.
Lemma compact_remaining_after4736 : size(idx_todo nut_segment_compact_002)=52854%nat.
Proof. Time vm_compute. reflexivity. Qed.
