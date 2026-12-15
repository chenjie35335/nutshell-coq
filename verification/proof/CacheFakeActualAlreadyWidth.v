From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CacheFakeProtocolBindings CacheFakeProtocolInitialization LoadSynchronizedReceiptExecution.
Module CacheFakeActualAlreadyWidth.







Lemma next_width {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 5585%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1.
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 5585%num 1 158%num
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_driver_body
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_reg_member CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_before CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_after CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_drive_after.
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem actual_width choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 size(Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))= 1.
Proof.
 move=>Run. destruct Run as[reset_inputs inputs states view Initialize Evaluate Prefix Trace|before after records Past Link Evaluate].
 - cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of].
   have[root[Root[_ Next]]]:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.already_initial_zero choices reset_inputs initial Initialize.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5585%num 1 158%num CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_suffix root Root CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_after CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.already_pending_frame.
   by rewrite Carry Next size_nseq.
 - destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels credit query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of].
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 5585%num 1 158%num CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.already_decl_after CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.already_pending_frame.
   rewrite Carry. exact(next_width v0).
Qed.
Print Assumptions actual_width.
Theorem actual_bits choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists bit,Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::bit].
Proof.
 move=>Run. have Width:=actual_width choices initial whole current records Run.
 destruct(Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))as[|bit[|next rest]];cbn in Width;try discriminate.
 by exists bit.
Qed.
Print Assumptions actual_bits.
End CacheFakeActualAlreadyWidth.
