From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CacheFakeProtocolBindings CacheFakeProtocolInitialization LoadSynchronizedReceiptExecution.
Module CacheFakeActualStateWidth.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=CacheFakeProtocolBindings.CacheFakeProtocolBindings.
Module Init:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.
Module C:=LoCircuit.LoCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Lemma next_width {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 size(Store.acc 5591%num(C.next_registers(V.view_state view)))=3.
Proof.
 have[word[Value Next]]:=A.lane_driver_value view 5591%num 3 158%num
 B.state_decl_prefix B.state_decl_suffix B.state_drive_prefix B.state_drive_suffix B.state_driver_body
 B.state_decl_split B.state_drive_split B.state_reg_member B.state_decl_before B.state_decl_after B.state_drive_after.
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem actual_width choices initial whole current records:
 S.execution choices initial whole current records ->
 size(Store.acc 5591%num(A.lane_store(E.actual choices current)))=3.
Proof.
 move=>Run. destruct Run as[reset_inputs inputs states view Initialize Evaluate Prefix Trace|before after records Past Link Evaluate].
 - cbn[E.actual E.point_of].
   have[root[Root[_ Next]]]:=Init.state_initial_zero choices reset_inputs initial Initialize.
   have Carry:=A.lane_current_carry view 5591%num 3 158%num B.state_decl_prefix B.state_decl_suffix root Root B.state_decl_split B.state_decl_after Init.state_pending_frame.
   by rewrite Carry Next size_nseq.
 - destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels credit query output v0 v1 Actual Prefix Trace].
   cbn[E.actual E.point_of].
   have Carry:=A.lane_current_carry v1 5591%num 3 158%num B.state_decl_prefix B.state_decl_suffix(V.view_state v0)(V.view_root v0)B.state_decl_split B.state_decl_after Init.state_pending_frame.
   rewrite Carry. exact(next_width v0).
Qed.
Print Assumptions actual_width.
End CacheFakeActualStateWidth.
