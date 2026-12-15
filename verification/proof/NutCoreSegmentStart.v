From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastLoEvaluation FastLoSegments FastKeyCertificates NutCoreSegmentSetup NutCoreSegmentCertificates NutCoreSegmentInitial NutCoreSegmentCode NutCoreSegmentPending MapCheckpoints IndexedCheckpoints.

Definition nut_seg_store_original : Store.t :=
 match nut_seg_compressed_initial with Some(store,_)=>store | None=>Store.empty end.
Definition nut_seg_store_data :=
 match nut_seg_initial_data_value with Some(data,_)=>data | None=>Store.M.this Store.empty end.
Definition initial_store_projection (initial : option(Store.t*Store.t)) : Store.t :=
 match initial with Some(s,_)=>s | None=>Store.empty end.
Definition initial_data_projection (initial : option(Store.M.Raw.tree BValueType.t*Store.M.Raw.tree BValueType.t)) :=
 match initial with Some(s,_)=>s | None=>Store.M.this Store.empty end.
Definition initial_raw_projection (initial : option(Store.t*Store.t)) :=
 match initial with Some(s,r)=>Some(Store.M.this s,Store.M.this r) | None=>None end.
Lemma initial_projection_commutes initial :
 Store.M.this(initial_store_projection initial)=initial_data_projection(initial_raw_projection initial).
Proof. destruct initial as[[s r]|];reflexivity. Qed.
Lemma nut_seg_store_data_correct : Store.M.this nut_seg_store_original=nut_seg_store_data.
Proof.
 change (Store.M.this(initial_store_projection nut_seg_compressed_initial)=initial_data_projection nut_seg_initial_data_value).
 rewrite initial_projection_commutes.
 change(initial_data_projection nut_seg_initial_data=initial_data_projection nut_seg_initial_data_value).
 exact(f_equal initial_data_projection nut_seg_initial_data_value_correct).
Qed.
Definition nut_seg_store_value := store_repack nut_seg_store_original nut_seg_store_data nut_seg_store_data_correct.
Lemma nut_seg_store_value_correct : nut_seg_store_value=nut_seg_store_original.
Proof. exact(store_repack_equal _ _ _). Qed.
Definition nut_seg_start_known := map fst nut_seg_inputs ++ nut_segment_register_ids.
Definition nut_seg_start : indexed_segment := IndexedSegment nut_segment_pending_ids
 nut_seg_start_known (key_set nut_seg_start_known) nut_seg_store_value nut_seg_types_value [::].
Lemma nut_seg_start_cache : known_cache_agrees (idx_known nut_seg_start) (idx_cache nut_seg_start).
Proof. change (known_cache_agrees nut_seg_start_known (key_set nut_seg_start_known)).
 exact(build_known_cache_correct nut_seg_start_known). Qed.
Lemma nut_seg_start_code : map nut_segment_code (idx_todo nut_seg_start)=firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts.
Proof. exact nut_segment_pending_code_correct. Qed.
Lemma nut_seg_start_known_correct : idx_known nut_seg_start=nut_seg_known.
Proof. unfold nut_seg_start_known,nut_seg_known. cbn [idx_known nut_seg_start].
 rewrite segment_actual_register_ids. reflexivity. Qed.
