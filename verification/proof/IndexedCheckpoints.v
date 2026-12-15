From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import FastKeyCertificates FastLoEvaluation FastLoSegments MapCheckpoints.

Record indexed_view := IndexedView {
 view_todo : seq VarOrder.T;
 view_known : seq VarOrder.T;
 view_store : Store.M.Raw.tree BValueType.t;
 view_types : VM.Raw.tree fgtyp;
 view_children : firrtl.LoCircuit.LoCircuit.circuit_state
}.
Definition view_of q := IndexedView (idx_todo q) (idx_known q)
 (Store.M.this (idx_store q)) (VM.this (idx_types q)) (idx_children q).
Definition rebuild_indexed q v (same : view_of q=v) : indexed_segment :=
 IndexedSegment (view_todo v) (view_known v) (key_set (view_known v))
  (store_repack (idx_store q) (view_store v) (f_equal view_store same))
  (types_repack (idx_types q) (view_types v) (f_equal view_types same))
  (view_children v).
Lemma rebuilt_cache q v same :
 known_cache_agrees (idx_known (rebuild_indexed q v same)) (idx_cache (rebuild_indexed q v same)).
Proof. exact (build_known_cache_correct _). Qed.

Lemma indexed_finish_recache choices phase path modules memories reads child code fuel q cache :
 known_cache_agrees (idx_known q) (idx_cache q) ->
 known_cache_agrees (idx_known q) cache ->
 segment_finish choices phase path modules memories reads child fuel (decode_segment code q) =
 segment_finish choices phase path modules memories reads child fuel
  (decode_segment code (IndexedSegment (idx_todo q) (idx_known q) cache (idx_store q) (idx_types q) (idx_children q))).
Proof.
 intros Agree Other. unfold segment_finish,decode_segment.
 cbn [seg_todo seg_known seg_cache seg_store seg_types seg_children idx_todo idx_known idx_cache idx_store idx_types idx_children].
 rewrite (fast_settle_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agree).
 rewrite (fast_settle_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ Other). reflexivity.
Qed.
Theorem rebuilt_finish_correct choices phase path modules memories reads child code fuel q v same :
 known_cache_agrees (idx_known q) (idx_cache q) ->
 segment_finish choices phase path modules memories reads child fuel (decode_segment code q) =
 segment_finish choices phase path modules memories reads child fuel (decode_segment code (rebuild_indexed q v same)).
Proof.
 destruct same. unfold rebuild_indexed.
 rewrite !store_repack_equal !types_repack_equal.
 intros Agree. apply indexed_finish_recache; [exact Agree|exact(build_known_cache_correct _)].
Qed.

Definition option_segment (fallback : indexed_segment) step :=
 match step with Some q=>q | None=>fallback end.
Lemma successful_view (fallback : indexed_segment) step v :
 option_map view_of step = Some v ->
 step = Some (option_segment fallback step) /\ view_of (option_segment fallback step)=v.
Proof.
 destruct step as[q|]; simpl; [|discriminate].
 intros H. split; [reflexivity|]. injection H. exact(fun H=>H).
Qed.
Lemma indexed_advance_cache choices phase path modules memories reads child code count q next :
 known_cache_agrees (idx_known q) (idx_cache q) ->
 indexed_advance choices phase path modules memories reads child code count q=Some next ->
 known_cache_agrees (idx_known next) (idx_cache next).
Proof.
 intros Agree Run.
 have Decoded : segment_advance choices phase path modules memories reads child count (decode_segment code q)=Some(decode_segment code next).
 { rewrite indexed_advance_decode Run. reflexivity. }
 exact (segment_advance_cache _ _ _ _ _ _ _ count (decode_segment code q) (decode_segment code next) Agree Decoded).
Qed.
Print Assumptions rebuilt_finish_correct.
Print Assumptions successful_view.
