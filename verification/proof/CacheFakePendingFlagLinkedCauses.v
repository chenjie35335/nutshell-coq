From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CacheFakePendingFlagCauses CacheFakeProtocolInitialization.
Module CacheFakePendingFlagLinkedCauses.
Module Facts:=CacheFakePendingFlagCauses.CacheFakePendingFlagCauses.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module B:=CacheFakeProtocolBindings.CacheFakeProtocolBindings.
Module Init:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.
Theorem flags_carry choices initial whole before after:
 E.link Q.LoadQueue choices initial whole before after ->
 Store.acc 5587%num(A.lane_store(E.actual choices after))=Store.acc 5587%num(C.next_registers(V.view_state(E.actual choices before))) /\
 Store.acc 5585%num(A.lane_store(E.actual choices after))=Store.acc 5585%num(C.next_registers(V.view_state(E.actual choices before))).
Proof.
 move=>Link. destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels credit query output v0 v1 Actual Prefix Trace].
 cbn[E.actual E.point_of]. split.
 - exact(A.lane_current_carry v1 5587%num 1 158%num B.need_decl_prefix B.need_decl_suffix(V.view_state v0)(V.view_root v0)B.need_decl_split B.need_decl_after Init.need_pending_frame).
 - exact(A.lane_current_carry v1 5585%num 1 158%num B.already_decl_prefix B.already_decl_suffix(V.view_state v0)(V.view_root v0)B.already_decl_split B.already_decl_after Init.already_pending_frame).
Qed.
Theorem actual_idle_clear choices initial whole before after records:
 S.execution choices initial whole before records ->E.link Q.LoadQueue choices initial whole before after ->
 Store.acc 5591%num(A.lane_store(E.actual choices before))=zeros 3 ->
 Store.acc 5587%num(A.lane_store(E.actual choices after))=zeros 1 /\
 Store.acc 5585%num(A.lane_store(E.actual choices after))=zeros 1.
Proof.
 move=>Run Link Idle. have[Need Already]:=flags_carry choices initial whole before after Link.
 rewrite Need Already. exact(Facts.actual_idle_clear choices initial whole before records Run Idle).
Qed.
Theorem actual_need_cause choices initial whole before after records:
 S.execution choices initial whole before records ->E.link Q.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 5587%num(A.lane_store(E.actual choices after)))=false ->
 is_zero(Store.acc 5587%num(A.lane_store(E.actual choices before)))=false \/
 is_zero(extract 0 0(Store.acc 140%num(A.lane_store(E.actual choices before))))=false.
Proof.
 move=>Run Link Hot. have[Need _]:=flags_carry choices initial whole before after Link.
 rewrite Need in Hot. exact(Facts.actual_need_cause choices initial whole before records Run Hot).
Qed.
Theorem actual_already_cause choices initial whole before after records:
 S.execution choices initial whole before records ->E.link Q.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 5585%num(A.lane_store(E.actual choices after)))=false ->
 is_zero(Store.acc 5585%num(A.lane_store(E.actual choices before)))=false \/
 (is_zero(Store.acc 142%num(A.lane_store(E.actual choices before)))=false /\
 is_zero(Store.acc 185%num(A.lane_store(E.actual choices before)))=false).
Proof.
 move=>Run Link Hot. have[_ Already]:=flags_carry choices initial whole before after Link.
 rewrite Already in Hot. exact(Facts.actual_already_cause choices initial whole before records Run Hot).
Qed.
Print Assumptions actual_idle_clear.
Print Assumptions actual_need_cause.
Print Assumptions actual_already_cause.
End CacheFakePendingFlagLinkedCauses.
