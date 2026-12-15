From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFOffsetRegisterBindings RFInitializationBase LoadSynchronizedReceiptExecution.
Module IBFOffsetReachableShape.







Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma next_size{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 51292%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 3.
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_reg_member IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_before IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_after.
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem current_size choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 size(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))= 3.
Proof.
 move=>Execution. destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past Link Eval].
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix Logic.eq_refl IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame Init.
   change(size(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3).
   rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix root Root IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame)Zero.
   exact(size_nseq _ _).
 - destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   change(size(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))= 3).
   rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame).
   exact(next_size v0).
Qed.
Theorem actual_shape choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists a b c,Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::a;b;c].
Proof.
 move=>Execution. have Width:=current_size choices initial whole current records Execution.
 destruct(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))as[|a[|b[|c[|d rest]]]];cbn in Width;try discriminate Width.
 exists a,b,c. reflexivity.
Qed.
Print Assumptions actual_shape.
End IBFOffsetReachableShape.
