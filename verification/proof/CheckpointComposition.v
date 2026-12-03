From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From firrtl Require Import LoFormalCircuit.
From NutProof Require Import FastLoEvaluation FastLoSegments IndexedCheckpoints.
Theorem indexed_checkpoint_compose choices phase path modules memories reads child code count q next v same :
 known_cache_agrees (idx_known q) (idx_cache q) ->
 indexed_advance choices phase path modules memories reads child code count q=Some next ->
 forall fuel,
 segment_finish choices phase path modules memories reads child (count+fuel) (decode_segment code q)=
 segment_finish choices phase path modules memories reads child fuel (decode_segment code (rebuild_indexed next v same)).
Proof.
 intros Agree Run fuel. rewrite segment_finish_advance indexed_advance_decode Run.
 apply rebuilt_finish_correct.
 exact(indexed_advance_cache _ _ _ _ _ _ _ _ count q next Agree Run).
Qed.
Print Assumptions indexed_checkpoint_compose.
Definition indexed_store_bst q v (same:view_of q=v) :=
 eq_rect _ (@Env_with_implicit_widths.Store.M.Raw.bst Env_with_implicit_widths.BValueType.t)
  (Env_with_implicit_widths.Store.M.is_bst (idx_store q)) _ (f_equal view_store same).
Definition indexed_types_bst q v (same:view_of q=v) :=
 eq_rect _ (@Var.VM.Raw.bst Env_with_implicit_widths.fgtyp)
  (Var.VM.is_bst (idx_types q)) _ (f_equal view_types same).
