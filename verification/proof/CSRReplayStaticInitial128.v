From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require NutCoreModel FastKeyCertificates FastLoEvaluation CSRReplayStaticSchedule.
Module CSRReplayStaticInitial128.
Definition initial_known := map LoCircuit.LoCircuit.port_id
 (filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports) ++
 LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts.
Definition initial_schedule := CSRReplayStaticSchedule.CSRReplayStaticSchedule.ScheduleState
 (FastLoEvaluation.fast_pending NutCoreModel.lo_module_0_stmts) initial_known
 (LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts)
 (FastKeyCertificates.key_set initial_known).
Definition prefix128 := CSRReplayStaticSchedule.CSRReplayStaticSchedule.advance_schedule 128 initial_schedule.
Definition prefix128_check := match prefix128 with Some _ => true | None => false end.
(* This computes only scheduler/type metadata. No data value, native result,
   successful formal execution, or original assertion is assumed. *)
Lemma actual_prefix128_checked : prefix128_check = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque prefix128.
Lemma actual_prefix128_exists : exists next, prefix128 = Some next.
Proof.
 have Checked:=actual_prefix128_checked.
 unfold prefix128_check in Checked.
 destruct prefix128 as [next|] eqn:Run; last discriminate.
 exists next. reflexivity.
Qed.
Print Assumptions actual_prefix128_checked.
Print Assumptions actual_prefix128_exists.
End CSRReplayStaticInitial128.
