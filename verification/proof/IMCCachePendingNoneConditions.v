From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CacheFakePendingFlagCauses CacheFakeActualNeedWidth ReferenceMemoryZeroStoreValues MscratchWriteOwnerZero ActualBooleanAndFactors FetchCacheEnqueueIdle CacheFirstIdleReturnSegment IMCFetchAcceptedCacheCapture CacheNoCaptureIdleStep MDUResetRegisterZero CacheFakeProtocolBindings.
Module IMCCachePendingNoneConditions.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac member:=apply FetchCacheEnqueueIdle.FetchCacheEnqueueIdle.pending;cbn[FetchCacheEnqueueIdle.FetchCacheEnqueueIdle.statements List.In];tauto.
Theorem need_blocks_enqueue choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Run Hot.
 have[need Need]:=CacheFakeActualNeedWidth.CacheFakeActualNeedWidth.actual_bits choices initial whole current records Run.
 rewrite Need in Hot. destruct need;last discriminate Hot.
 have[T5635 E5635]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::]_ _ 5635%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)5635%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5587%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5635%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Fuint 1)in T5635.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E5635. cbn[LoFirrtl.type_of_fexpr]in E5635.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)5587%num(Fuint 1)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))Need in E5635.
 change(Store.acc 5635%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false])in E5635.
 have[T5636 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::]_ _ 5636%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)5636%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5591%num)(@Econst VarOrder.T(Fuint 3)[::true;false;true]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5636%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Fuint 1)in T5636.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::]_ _ 5596%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)5596%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5636%num)(@Eref VarOrder.T 5635%num))ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T5636 T5635 in Value.
 have Off:is_zero(Store.acc 5596%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
 { rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right. by rewrite E5635. }
 have ResponseZero:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)185%num 5596%num Off
 (ActualFlatEdgeView.ActualFlatEdgeView.view_connections(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)185%num(@Eref VarOrder.T 5596%num)ltac:(member)).
 case Enqueue:(is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first reflexivity.
 have[_ Bad]:=FetchCacheEnqueueIdle.FetchCacheEnqueueIdle.enqueue_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Enqueue. by rewrite ResponseZero in Bad.

Qed.
Theorem idle_unaccepted_after choices reset_sample initial whole before after records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle choices before ->~IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle choices after.
Proof.
 move=>Init Domain Run Link Idle Unaccepted.
 have Clear:is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
 { case Capture:(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first reflexivity.
   exfalso. apply Unaccepted. exact(proj1(IMCFetchAcceptedCacheCapture.IMCFetchAcceptedCacheCapture.actual_capture_iff choices reset_sample initial whole before records Init Domain Run)Capture). }
 rewrite/CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle(CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.state_carry choices initial whole before after Link).
 exact(CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_no_capture_next(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Idle Clear).
Qed.
Theorem reset_idle_after choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle choices after.
Proof.
 move=>Link Reset.
 have StateNext:=MDUResetRegisterZero.MDUResetRegisterZero.zero_reset_next(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)5591%num 3 158%num 157%num 5590%num
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_suffix
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_reg_member CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_before CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_after Reset.
 rewrite/CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle(CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.state_carry choices initial whole before after Link). exact StateNext.
Qed.
Print Assumptions need_blocks_enqueue.
Print Assumptions reset_idle_after.
End IMCCachePendingNoneConditions.
