From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFFinishPrediction IBFCompressedFinishControlPartition IBFCompressedPacketActualReady IMCPCJointInvariantDraft IMCFetchRequestConsumeAnchor IMCFetchRequestHeadChainFields IMCCaptureControlFacts DUTIBFStateBindings DUTIBFStateInitialization.
Module IMCPCCompressedFinishCursor.











Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending extra upper middle:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 3(if middle then (if upper then 6 else 2) else (if upper then 4 else 0)) ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 (middle||nth false(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))0)=true ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
Proof.
 move=>Init Domain Run Trace Link Capture State Offset Compressed Finish.
 have[V0[R0[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 have Fire:(lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=true by rewrite V0 R0.
 have[NextIdle Finished]:=IBFCompressedFinishControlPartition.IBFCompressedFinishControlPartition.actual_finish(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra upper middle State Offset Compressed Fire Mask Finish.
 have Ready:Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true].
 { rewrite(IBFCompressedPacketActualReady.IBFCompressedPacketActualReady.actual_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra upper middle State Offset Compressed Input Mask) V0 R0 Finish. reflexivity. }
 have Prediction:=IBFFinishPrediction.IBFFinishPrediction.actual_finish(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)extra State Finished Mask.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by rewrite Input.
 have Fields:=IMCFetchRequestHeadChainFields.IMCFetchRequestHeadChainFields.actual_head choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 destruct Fields as(e0 & t0 & i0 & r0 & Queue0 & Tag0 & Accepted & PC & NPC & Tail).
 have Width:size(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))= 39.
 { rewrite NPC/FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_npc/FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc size_high. reflexivity. }
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Prediction.
 have Consumed:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.actual_consumption choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Active Ready QueueReset QueueFlush.
 destruct Consumed as(e1 & t1 & i1 & r1 & c1 & relay1 & q1 & p1 & Queue1 & Tag1 & After & Chain).
 rewrite Queue0 in Queue1. injection Queue1 as Same _. subst e1.
 rewrite Tag0 in Tag1. injection Tag1 as SameId SameRequest. subst i1 r1.
 exists c1,relay1,q1,p1. split;first exact After.
 split.
 - destruct Link as[k older a0 s0 a1 s1 tok stores entry labels cache0 query output v0 v1 Actual Prefix Known].
   rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame).
   exact NextIdle.
 - change (FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from (Store.acc 51298%num (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))
      (IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after q1 ++ IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources p1)
      (IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after)).
   by rewrite Prediction NPC.
Qed.
Print Assumptions actual_step.
End IMCPCCompressedFinishCursor.
