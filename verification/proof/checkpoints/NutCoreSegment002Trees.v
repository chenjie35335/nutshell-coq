From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import IndexedCheckpoints.
From NutProof.checkpoints Require Import NutCoreSegment002.
Time Definition checkpoint_store_002 := Eval lazy in view_store nut_segment_view_002.
Lemma checkpoint_store_002_correct : view_store nut_segment_view_002=checkpoint_store_002.
Proof. reflexivity. Qed.
Time Definition checkpoint_types_002 := Eval lazy in view_types nut_segment_view_002.
Lemma checkpoint_types_002_correct : view_types nut_segment_view_002=checkpoint_types_002.
Proof. reflexivity. Qed.
Time Definition checkpoint_children_002 := Eval lazy in view_children nut_segment_view_002.
Lemma checkpoint_children_002_correct : view_children nut_segment_view_002=checkpoint_children_002.
Proof. reflexivity. Qed.
