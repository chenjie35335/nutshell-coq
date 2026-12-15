From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CacheFakeActualStateWidth ActualBooleanAndFactors FetchRequestHandshakeControl ReferenceImmediateMuxSemantics IMCFetchAcceptedCacheCapture CacheFakePendingFlagLinkedCauses.
Module IMCFetchAcceptedIdleSeed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem capture_idle choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 3.
Proof.
 move=>Run Capture.
 have[Idle _]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)5630%num 187%num 156%num
 ltac:(apply FetchRequestHandshakeControl.FetchRequestHandshakeControl.field_type;cbn[FetchRequestHandshakeControl.FetchRequestHandshakeControl.fields List.In];tauto)ltac:(apply FetchRequestHandshakeControl.FetchRequestHandshakeControl.field_type;cbn[FetchRequestHandshakeControl.FetchRequestHandshakeControl.fields List.In];tauto)
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(462,45)5630%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 187%num)(@Eref VarOrder.T 156%num))Logic.eq_refl Logic.eq_refl)Capture.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)187%num 5597%num 1
 ltac:(apply FetchRequestHandshakeControl.FetchRequestHandshakeControl.control_equation_pending;cbn[FetchRequestHandshakeControl.FetchRequestHandshakeControl.control_equation_statements List.In];tauto)
 ltac:(apply FetchRequestHandshakeControl.FetchRequestHandshakeControl.field_type;cbn[FetchRequestHandshakeControl.FetchRequestHandshakeControl.fields List.In];tauto).
 have[_ Guard]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::]_ _ 5597%num _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(462,27)5597%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5591%num)(@Econst VarOrder.T(Fuint 3)(zeros 3)))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in Guard.
 have Width:=CacheFakeActualStateWidth.CacheFakeActualStateWidth.actual_width choices initial whole current records Run.
 cbn[LoFirrtl.ebinop_op]in Guard. rewrite size_nseq /= !zext0 in Guard. cbn[LoFirrtl.binop_bcmp]in Guard. rewrite Width ?size_nseq /= !zext0 in Guard.
 rewrite Alias Guard in Idle.
 case Equal:(Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))==zeros 3)in Idle.
 - exact(elimT eqP Equal).
 - discriminate Idle.
Qed.
Theorem actual_accepted_idle choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 3.
Proof.
 move=>Init Domain Run Accepted. apply(capture_idle choices initial whole current records Run).
 exact(proj2(IMCFetchAcceptedCacheCapture.IMCFetchAcceptedCacheCapture.actual_capture_iff choices reset_sample initial whole current records Init Domain Run)Accepted).
Qed.
Theorem actual_flags_after_accepted choices reset_sample initial whole before after records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=zeros 1 /\Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=zeros 1.
Proof.
 move=>Init Domain Run Link Accepted.
 exact(CacheFakePendingFlagLinkedCauses.CacheFakePendingFlagLinkedCauses.actual_idle_clear choices initial whole before after records Run Link(actual_accepted_idle choices reset_sample initial whole before records Init Domain Run Accepted)).
Qed.
End IMCFetchAcceptedIdleSeed.
