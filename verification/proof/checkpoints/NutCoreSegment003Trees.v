From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import IndexedCheckpoints.
From NutProof.checkpoints Require Import NutCoreSegment003.
Time Definition checkpoint_store_003 := Eval lazy in view_store nut_segment_view_003.
Lemma checkpoint_store_003_correct : view_store nut_segment_view_003=checkpoint_store_003.
Proof. reflexivity. Qed.
Time Definition checkpoint_types_003 := Eval lazy in view_types nut_segment_view_003.
Lemma checkpoint_types_003_correct : view_types nut_segment_view_003=checkpoint_types_003.
Proof. reflexivity. Qed.
Time Definition checkpoint_children_003 := Eval lazy in view_children nut_segment_view_003.
Lemma checkpoint_children_003_correct : view_children nut_segment_view_003=checkpoint_children_003.
Proof. reflexivity. Qed.
