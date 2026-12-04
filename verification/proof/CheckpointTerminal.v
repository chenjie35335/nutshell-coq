From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import FastLoEvaluation FastLoSegments.

(* Terminal checking inspects only checkpoint metadata, not the model again. *)
Lemma indexed_terminal_finish choices phase path modules memories reads child code fuel q :
 idx_todo q = [::] ->
 segment_finish choices phase path modules memories reads child fuel (decode_segment code q) =
 Some (idx_store q, idx_types q, idx_known q, idx_children q).
Proof.
 intro Done. unfold segment_finish, decode_segment.
 cbn [seg_todo seg_known seg_cache seg_store seg_types seg_children].
 rewrite Done. destruct fuel; reflexivity.
Qed.

Theorem indexed_terminal_prefix choices phase path modules memories reads child code count start q :
 (forall fuel,
 segment_finish choices phase path modules memories reads child (count + fuel) (decode_segment code start) =
 segment_finish choices phase path modules memories reads child fuel (decode_segment code q)) ->
 idx_todo q = [::] ->
 segment_finish choices phase path modules memories reads child count (decode_segment code start) =
 Some (idx_store q, idx_types q, idx_known q, idx_children q).
Proof.
 intros Prefix Done.
 have AtZero := Prefix 0. rewrite addn0 in AtZero.
 rewrite AtZero. exact (indexed_terminal_finish _ _ _ _ _ _ _ _ _ _ Done).
Qed.
Print Assumptions indexed_terminal_prefix.
