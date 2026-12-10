From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import IMIntrNOReportBindings IMIntrNOObservation IMInterruptPayloadStrictRun IMInterruptMaskLocal RFInitializationBase FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
Module IMIntrNOStrictRun.
Module B:=IMIntrNOReportBindings.IMIntrNOReportBindings.
Module O:=IMIntrNOObservation.IMIntrNOObservation.
Module IRQ:=IMInterruptPayloadStrictRun.IMInterruptPayloadStrictRun.
Module Mask:=IMInterruptMaskLocal.IMInterruptMaskLocal.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Theorem first_zero choices reset_inputs initial phase inputs states
 (view:V.edge_view choices phase initial inputs states)delay:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc(B.reg delay)(A.lane_store view)=zeros 4.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(B.reg delay)4 41545%num(B.decl_prefix delay)(B.decl_suffix delay)Logic.eq_refl(B.decl_split delay)(B.decl_after delay)(B.pending_frame delay)Init.
 have Carry:=A.lane_current_carry view(B.reg delay)4 41545%num(B.decl_prefix delay)(B.decl_suffix delay)state Root(B.decl_split delay)(B.decl_after delay)(B.pending_frame delay).
 by rewrite Carry Next.
Qed.
Lemma next_value {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)delay:
 Store.acc(B.reg delay)(C.next_registers(V.view_state view))=C.fit(Fuint 4)(Store.acc(B.source delay)(A.lane_store view)).
Proof.
 have[word[Value Next]]:=A.lane_driver_value view(B.reg delay)4 41545%num(B.decl_prefix delay)(B.decl_suffix delay)(B.drive_prefix delay)(B.drive_suffix delay)(B.driver delay)(B.decl_split delay)(B.drive_split delay)(B.is_reg delay)(B.decl_before delay)(B.decl_after delay)(B.drive_after delay).
 change(Some(Store.acc(B.source delay)(A.lane_store view))=Some word)in Value.
 injection Value as Same. by rewrite -Same in Next.
Qed.
Theorem report_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall delay,Store.acc(B.reg delay)(A.lane_store(P.actual choices current))=zeros 4.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>delay. exact(first_zero choices reset_inputs initial(F.Cycle 0)inputs states view delay Init).
 - have Raise:=IRQ.raise_intr_zero choices reset_sample initial whole Initialize Domain before records Past.
   have SourceZero:=Mask.report_source_zero(P.actual choices before)Raise.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.cycle P.states P.inputs P.actual P.tokens P.stores]in IH,SourceZero|-*.
   move=>delay.
   have Carry:=A.lane_current_carry v1(B.reg delay)4 41545%num(B.decl_prefix delay)(B.decl_suffix delay)(V.view_state v0)(V.view_root v0)(B.decl_split delay)(B.decl_after delay)(B.pending_frame delay).
   rewrite Carry(next_value v0 delay). apply O.fit_zero.
   destruct delay.
   + change(is_zero(Store.acc(B.reg false)(A.lane_store v0))=true). by rewrite(IH false)zeros_is_zero.
   + exact SourceZero.
Qed.
Theorem original_at_point choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 lo_assert_backend_wbu_checker_assert_88_9 choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof. move=>Init Domain current records Execution. apply(O.original_at_view(P.actual choices current)). exact(report_zero choices reset_sample initial whole Init Domain current records Execution true). Qed.
End IMIntrNOStrictRun.
Print Assumptions IMIntrNOStrictRun.original_at_point.
