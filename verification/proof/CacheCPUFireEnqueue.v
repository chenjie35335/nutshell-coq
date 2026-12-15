From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CacheFakeWaitRespNoEnqueueCause.
Module CacheCPUFireEnqueue.




Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac pending:=apply CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.pending;cbn[CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.statements List.In];tauto.
Ltac typ:=apply CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.field_type;cbn[CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.fields List.In];tauto.
Theorem actual_fire_or_flush:
 is_zero(Store.acc 142%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 185%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/
 is_zero(Store.acc 51613%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Ready Response. case Flush:(is_zero(Store.acc 51613%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by right.
 left. have Source:=CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.ready_no_flush_source view Ready Flush.
 have Valid:=CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.response_no_flush_valid view Response Flush.
 have[T48260 E48260]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 48260%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 48260%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 46587%num)(@Eref VarOrder.T 46398%num))ltac:(pending))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T48260,E48260.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E48260. cbn[LoFirrtl.type_of_fexpr]in E48260.
 rewrite(CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.field_type view 46587%num ltac:(cbn[CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.fields List.In];tauto))(CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.field_type view 46398%num ltac:(cbn[CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.fields List.In];tauto))Source Valid in E48260.
 rewrite(CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.field_type view 46587%num ltac:(cbn[CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.fields List.In];tauto))(CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.field_type view 46398%num ltac:(cbn[CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.fields List.In];tauto))in T48260.
 change(Store.acc 48260%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E48260.
 have[_ E48096]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 48096%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 48096%num(@Eref VarOrder.T 48260%num)ltac:(pending))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in E48096. rewrite T48260 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E48260 in E48096. exact E48096.
Qed.
Theorem actual_suppressed_fire_flush:
 is_zero(Store.acc 142%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 185%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 51613%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Ready Response Quiet. destruct(actual_fire_or_flush Ready Response)as[Enqueue|Flush];last exact Flush.
 by rewrite Enqueue in Quiet.
Qed.
End Actual.
Print Assumptions actual_suppressed_fire_flush.
End CacheCPUFireEnqueue.
