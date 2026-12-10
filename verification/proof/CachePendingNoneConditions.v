From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CacheFakePendingFlagCauses CacheFakeActualNeedWidth ReferenceMemoryZeroStoreValues MscratchWriteOwnerZero ActualBooleanAndFactors FetchCacheEnqueueIdle CacheFirstIdleReturnSegment IMFetchAcceptedCacheCapture CacheNoCaptureIdleStep MDUResetRegisterZero CacheFakeProtocolBindings.
Module CachePendingNoneConditions.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module K:=CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=FetchCacheEnqueueIdle.FetchCacheEnqueueIdle.
Module Z:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Theorem need_blocks_enqueue choices initial whole current records:
 S.execution choices initial whole current records ->
 is_zero(Store.acc 5587%num(A.lane_store(P.actual choices current)))=false ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=true.
Proof.
 move=>Run Hot.
 have[need Need]:=CacheFakeActualNeedWidth.CacheFakeActualNeedWidth.actual_bits choices initial whole current records Run.
 rewrite Need in Hot. destruct need;last discriminate Hot.
 have[T5635 E5635]:=Fit.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current))[::]_ _ 5635%num _
 (V.view_nodes(P.actual choices current)5635%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5587%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5635%num(V.view_types(P.actual choices current))=Fuint 1)in T5635.
 rewrite LoExpressionFacts.value_binary Fit.value_ref Fit.value_literal in E5635. cbn[LoFirrtl.type_of_fexpr]in E5635.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type(P.actual choices current)5587%num(Fuint 1)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))Need in E5635.
 change(Store.acc 5635%num(A.lane_store(P.actual choices current))=[::false])in E5635.
 have[T5636 _]:=Fit.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current))[::]_ _ 5636%num _
 (V.view_nodes(P.actual choices current)5636%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5591%num)(@Econst VarOrder.T(Fuint 3)[::true;false;true]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5636%num(V.view_types(P.actual choices current))=Fuint 1)in T5636.
 have[_ Value]:=Fit.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices current))[::]_ _ 5596%num _
 (V.view_nodes(P.actual choices current)5596%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5636%num)(@Eref VarOrder.T 5635%num))ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !Fit.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T5636 T5635 in Value.
 have Off:is_zero(Store.acc 5596%num(A.lane_store(P.actual choices current)))=true.
 { rewrite Value. apply W.zero_fit. apply W.zero_band_uint_right. by rewrite E5635. }
 have ResponseZero:=Z.connection_zero(P.actual choices current)185%num 5596%num Off
 (V.view_connections(P.actual choices current)185%num(@Eref VarOrder.T 5596%num)ltac:(member)).
 case Enqueue:(is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current))));first reflexivity.
 have[_ Bad]:=B.enqueue_ready(P.actual choices current)Enqueue. by rewrite ResponseZero in Bad.

Qed.
Theorem idle_unaccepted_after choices reset_sample initial whole before after records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 K.idle choices before ->~IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted(A.lane_store(P.actual choices before)) ->K.idle choices after.
Proof.
 move=>Init Domain Run Link Idle Unaccepted.
 have Clear:is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before)))=true.
 { case Capture:(is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before))));first reflexivity.
   exfalso. apply Unaccepted. exact(proj1(IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_capture_iff choices reset_sample initial whole before records Init Domain Run)Capture). }
 rewrite/K.idle(K.state_carry choices initial whole before after Link).
 exact(CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_no_capture_next(P.actual choices before)Idle Clear).
Qed.
Theorem reset_idle_after choices initial whole before after:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 157%num(A.lane_store(P.actual choices before)))=false ->K.idle choices after.
Proof.
 move=>Link Reset.
 have StateNext:=MDUResetRegisterZero.MDUResetRegisterZero.zero_reset_next(P.actual choices before)5591%num 3 158%num 157%num 5590%num
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_suffix
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_reg_member CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_before CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_after Reset.
 rewrite/K.idle(K.state_carry choices initial whole before after Link). exact StateNext.
Qed.
Print Assumptions need_blocks_enqueue.
Print Assumptions reset_idle_after.
End CachePendingNoneConditions.
