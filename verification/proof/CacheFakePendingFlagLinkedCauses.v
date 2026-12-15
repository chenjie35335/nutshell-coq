From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CacheFakePendingFlagCauses CacheFakeProtocolInitialization.
Module CacheFakePendingFlagLinkedCauses.









Theorem flags_carry choices initial whole before after:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 5587%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 5585%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Link. destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels credit query output v0 v1 Actual Prefix Trace].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. split.
 - exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 5587%num 1 158%num NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.need_decl_after NutProof.CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.need_pending_frame).
 - exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 5585%num 1 158%num NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_after NutProof.CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.already_pending_frame).
Qed.
Theorem actual_idle_clear choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=zeros 3 ->
 Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=zeros 1 /\
 Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=zeros 1.
Proof.
 move=>Run Link Idle. have[Need Already]:=flags_carry choices initial whole before after Link.
 rewrite Need Already. exact(NutProof.CacheFakePendingFlagCauses.CacheFakePendingFlagCauses.actual_idle_clear choices initial whole before records Run Idle).
Qed.
Theorem actual_need_cause choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 is_zero(Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false \/
 is_zero(extract 0 0(Store.acc 140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=false.
Proof.
 move=>Run Link Hot. have[Need _]:=flags_carry choices initial whole before after Link.
 rewrite Need in Hot. exact(NutProof.CacheFakePendingFlagCauses.CacheFakePendingFlagCauses.actual_need_cause choices initial whole before records Run Hot).
Qed.
Theorem actual_already_cause choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 is_zero(Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false \/
 (is_zero(Store.acc 142%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false /\
 is_zero(Store.acc 185%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false).
Proof.
 move=>Run Link Hot. have[_ Already]:=flags_carry choices initial whole before after Link.
 rewrite Already in Hot. exact(NutProof.CacheFakePendingFlagCauses.CacheFakePendingFlagCauses.actual_already_cause choices initial whole before records Run Hot).
Qed.
Print Assumptions actual_idle_clear.
Print Assumptions actual_need_cause.
Print Assumptions actual_already_cause.
End CacheFakePendingFlagLinkedCauses.
