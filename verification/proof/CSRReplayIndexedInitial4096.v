From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require NutCoreModel NutCoreSegmentCode NutCoreSegmentPending FastKeyCertificates FastLoEvaluation CSRReplayIndexedSchedule CSRReplayPairedSchedule CSRReplayStaticSchedule CSRReplayStaticInitial128.
Module CSRReplayIndexedInitial4096.
Definition initial_indexed := CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.IndexedSchedule
 NutCoreSegmentPending.nut_segment_pending_ids
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known
 (LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts)
 (FastKeyCertificates.key_set CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known).
Local Opaque NutCoreModel.lo_module_0_stmts.
Lemma decode_initial : CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.decode NutCoreSegmentCertificates.nut_segment_code initial_indexed =
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Proof.
 unfold CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.decode, initial_indexed,
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
 cbn [CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_todo
  CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_known CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_types
  CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_cache].
 rewrite NutCoreSegmentPending.nut_segment_pending_code_correct FastLoEvaluation.fast_pending_correct.
 reflexivity.
Qed.
Local Transparent NutCoreModel.lo_module_0_stmts.
Definition prefix4096 := CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_advance
 NutCoreSegmentCertificates.nut_segment_code 4096 initial_indexed.
Local Opaque NutCoreModel.lo_module_0_stmts initial_indexed
 NutCoreSegmentPending.nut_segment_pending_ids NutCoreSegmentCertificates.nut_segment_code
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Lemma decoded_prefix_success next : prefix4096 = Some next ->
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule 4096
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule =
 Some (CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.decode NutCoreSegmentCertificates.nut_segment_code next).
Proof.
 move=>Run. unfold prefix4096 in Run.
 rewrite <- decode_initial, CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.indexed_advance_decode.
 rewrite Run. reflexivity.
Qed.
Definition prefix4096_check := match prefix4096 with Some _ => true | None => false end.
(* Actual first-ready metadata only: no data evaluator and no native Some. *)
Local Transparent NutCoreModel.lo_module_0_stmts initial_indexed
 NutCoreSegmentPending.nut_segment_pending_ids NutCoreSegmentCertificates.nut_segment_code
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Lemma actual_prefix4096_checked : prefix4096_check = true.
Proof.
 unfold prefix4096_check,prefix4096.
 rewrite <- (CSRReplayPairedSchedule.CSRReplayPairedSchedule.paired_advance_correct
  NutCoreSegmentCertificates.nut_segment_code 4096 initial_indexed).
 vm_compute. reflexivity.
Qed.
Local Opaque prefix4096 NutCoreModel.lo_module_0_stmts initial_indexed
 NutCoreSegmentPending.nut_segment_pending_ids NutCoreSegmentCertificates.nut_segment_code
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Lemma actual_indexed_prefix4096_exists : exists next, prefix4096 = Some next.
Proof.
 have Check:=actual_prefix4096_checked. unfold prefix4096_check in Check.
 destruct prefix4096 as [next|] eqn:Run; last discriminate.
 exists next. reflexivity.
Qed.
Theorem actual_prefix4096_exists : exists next,
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule 4096
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule =
 Some (CSRReplayIndexedSchedule.CSRReplayIndexedSchedule.decode NutCoreSegmentCertificates.nut_segment_code next).
Proof.
 have [next Run]:=actual_indexed_prefix4096_exists. exists next.
 exact (decoded_prefix_success next Run).
Qed.
Print Assumptions actual_prefix4096_checked.
Print Assumptions actual_prefix4096_exists.
End CSRReplayIndexedInitial4096.
