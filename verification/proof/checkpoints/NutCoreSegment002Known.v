From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import IndexedCheckpoints.
From NutProof.checkpoints Require Import NutCoreSegment002.
Time Definition checkpoint_known_002 := Eval lazy in view_known nut_segment_view_002.
Lemma checkpoint_known_002_correct : view_known nut_segment_view_002=checkpoint_known_002.
Proof. reflexivity. Qed.
