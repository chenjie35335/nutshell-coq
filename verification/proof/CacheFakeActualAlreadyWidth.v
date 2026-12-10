From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CacheFakeProtocolBindings CacheFakeProtocolInitialization LoadSynchronizedReceiptExecution.
Module CacheFakeActualAlreadyWidth.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=CacheFakeProtocolBindings.CacheFakeProtocolBindings.
Module Init:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.
Module C:=LoCircuit.LoCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Lemma next_width {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 size(Store.acc 5585%num(C.next_registers(V.view_state view)))= 1.
Proof.
 have[word[Value Next]]:=A.lane_driver_value view 5585%num 1 158%num
 B.already_decl_prefix B.already_decl_suffix B.already_drive_prefix B.already_drive_suffix B.already_driver_body
 B.already_decl_split B.already_drive_split B.already_reg_member B.already_decl_before B.already_decl_after B.already_drive_after.
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem actual_width choices initial whole current records:
 S.execution choices initial whole current records ->
 size(Store.acc 5585%num(A.lane_store(E.actual choices current)))= 1.
Proof.
 move=>Run. destruct Run as[reset_inputs inputs states view Initialize Evaluate Prefix Trace|before after records Past Link Evaluate].
 - cbn[E.actual E.point_of].
   have[root[Root[_ Next]]]:=Init.already_initial_zero choices reset_inputs initial Initialize.
   have Carry:=A.lane_current_carry view 5585%num 1 158%num B.already_decl_prefix B.already_decl_suffix root Root B.already_decl_split B.already_decl_after Init.already_pending_frame.
   by rewrite Carry Next size_nseq.
 - destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels credit query output v0 v1 Actual Prefix Trace].
   cbn[E.actual E.point_of].
   have Carry:=A.lane_current_carry v1 5585%num 1 158%num B.already_decl_prefix B.already_decl_suffix(V.view_state v0)(V.view_root v0)B.already_decl_split B.already_decl_after Init.already_pending_frame.
   rewrite Carry. exact(next_width v0).
Qed.
Print Assumptions actual_width.
Theorem actual_bits choices initial whole current records:
 S.execution choices initial whole current records ->
 exists bit,Store.acc 5585%num(A.lane_store(E.actual choices current))=[::bit].
Proof.
 move=>Run. have Width:=actual_width choices initial whole current records Run.
 destruct(Store.acc 5585%num(A.lane_store(E.actual choices current)))as[|bit[|next rest]];cbn in Width;try discriminate.
 by exists bit.
Qed.
Print Assumptions actual_bits.
End CacheFakeActualAlreadyWidth.
