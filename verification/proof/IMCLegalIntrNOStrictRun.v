From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import IMIntrNOReportBindings IMIntrNOObservation IMCLegalInterruptPayloadStrictRun IMInterruptMaskLocal RFInitializationBase FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
Module IMCLegalIntrNOStrictRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem first_zero choices reset_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)delay:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc(IMIntrNOReportBindings.IMIntrNOReportBindings.reg delay)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(IMIntrNOReportBindings.IMIntrNOReportBindings.reg delay)4 41545%num(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_prefix delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_suffix delay)Logic.eq_refl(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_split delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_after delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.pending_frame delay)Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(IMIntrNOReportBindings.IMIntrNOReportBindings.reg delay)4 41545%num(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_prefix delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_suffix delay)state Root(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_split delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_after delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.pending_frame delay).
 by rewrite Carry Next.
Qed.
Lemma next_value {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)delay:
 Store.acc(IMIntrNOReportBindings.IMIntrNOReportBindings.reg delay)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc(IMIntrNOReportBindings.IMIntrNOReportBindings.source delay)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(IMIntrNOReportBindings.IMIntrNOReportBindings.reg delay)4 41545%num(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_prefix delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_suffix delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.drive_prefix delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.drive_suffix delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.driver delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_split delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.drive_split delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.is_reg delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_before delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_after delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.drive_after delay).
 change(Some(Store.acc(IMIntrNOReportBindings.IMIntrNOReportBindings.source delay)(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. by rewrite -Same in Next.
Qed.
Theorem report_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall delay,Store.acc(IMIntrNOReportBindings.IMIntrNOReportBindings.reg delay)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 4.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>delay. exact(first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view delay Init).
 - have Raise:=IMCLegalInterruptPayloadStrictRun.IMCLegalInterruptPayloadStrictRun.raise_intr_zero choices reset_sample initial whole Initialize Domain before records Past.
   have SourceZero:=IMInterruptMaskLocal.IMInterruptMaskLocal.report_source_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Raise.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in IH,SourceZero|-*.
   move=>delay.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(IMIntrNOReportBindings.IMIntrNOReportBindings.reg delay)4 41545%num(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_prefix delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_suffix delay)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_split delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.decl_after delay)(IMIntrNOReportBindings.IMIntrNOReportBindings.pending_frame delay).
   rewrite Carry(next_value v0 delay). apply IMIntrNOObservation.IMIntrNOObservation.fit_zero.
   destruct delay.
   + change(is_zero(Store.acc(IMIntrNOReportBindings.IMIntrNOReportBindings.reg false)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true). by rewrite(IH false)zeros_is_zero.
   + exact SourceZero.
Qed.
Theorem original_at_point choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 lo_assert_backend_wbu_checker_assert_88_9 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof. move=>Init Domain current records Execution. apply(IMIntrNOObservation.IMIntrNOObservation.original_at_view(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)). exact(report_zero choices reset_sample initial whole Init Domain current records Execution true). Qed.
End IMCLegalIntrNOStrictRun.
