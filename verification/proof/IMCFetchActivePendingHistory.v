From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchActivePendingStep IMCFetchPhysicalTagFlow.
Module IMCFetchActivePendingHistory.
Inductive history choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->FetchRequestTagHistory.FetchRequestTagHistory.source->FetchRequestTagHistory.FetchRequestTagHistory.source->FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->FetchRequestTagHistory.FetchRequestTagHistory.source->Prop:=
| start:forall reset_inputs inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)None
| step:forall before after cache relay q first pending records head enq reset,
 history choices initial whole before cache relay q first pending ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 head<4 ->Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 head ->
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::enq] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::reset] ->
 IMCFetchNonemptyRequestTags.IMCFetchNonemptyRequestTags.joint choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices after)
 (FetchRequestTagHistory.FetchRequestTagHistory.next_cache(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache relay)
 (FetchRequestTagHistory.FetchRequestTagHistory.next_relay(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))relay)
 (FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache)) ->
 history choices initial whole after
 (FetchRequestTagHistory.FetchRequestTagHistory.next_cache(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache relay)
 (FetchRequestTagHistory.FetchRequestTagHistory.next_relay(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))relay)
 (FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache))first
 (IMCFetchActivePendingStep.IMCFetchActivePendingStep.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))pending).
Theorem physical choices initial whole current cache relay q first pending:
 history choices initial whole current cache relay q first pending ->IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole current cache relay q first.
Proof.
 move=>Trace. induction Trace as[reset_inputs inputs states view Init Eval|before after cache relay q first pending records head enq reset Past IH Run Link Bound Head Enq Reset Next].
 - exact(IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.start choices initial whole reset_inputs inputs states view Init Eval).
 - exact(IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.step choices initial whole before after cache relay q first records head enq reset IH Run Link Bound Head Enq Reset Next).
Qed.
Theorem invariant choices reset_sample initial whole current cache relay q first pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->history choices initial whole current cache relay q first pending ->IMCFetchActivePendingStep.IMCFetchActivePendingStep.good choices current cache pending.
Proof.
 move=>Initialize Domain Trace. induction Trace as[reset_inputs inputs states view Init Eval|before after cache relay q first pending records head enq reset Past IH Run Link Bound Head Enq Reset Next].
 - left. have[root[Root[_ Idle]]]:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_initial_zero choices reset_inputs initial Init.
   exact(IMCFetchNonemptyRequestTags.IMCFetchNonemptyRequestTags.idle_current view(ex_intro _ root(conj Root Idle))).
 - exact(IMCFetchActivePendingStep.IMCFetchActivePendingStep.actual_preserve choices reset_sample initial whole before after records cache relay pending Initialize Domain Run Link IH).
Qed.
Theorem actual_prefix choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists cache relay q first pending,history choices initial whole current cache relay q first pending.
Proof.
 move=>Initialize Domain Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - eexists;eexists;eexists;eexists;eexists. exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[cache[relay[q[first[pending Trace]]]]]:=IH.
   have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _(physical _ _ _ _ _ _ _ _ _ Trace).
   have[head[enq[reset[Bound[Head[Enq[Reset Next]]]]]]]:=IMCFetchNonemptyRequestTagsStep.IMCFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Initialize Domain Past Link Joint.
   eexists;eexists;eexists;exists first;eexists.
   exact(step choices initial whole before after cache relay q first pending records head enq reset Trace Past Link Bound Head Enq Reset Next).
Qed.
Theorem response_has_pending choices reset_sample initial whole current records cache relay q first pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 history choices initial whole current cache relay q first pending ->
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists tag,pending=Some tag /\cache=Some tag.
Proof.
 move=>Init Domain Run Trace Enq. have Good:=invariant choices reset_sample initial whole current cache relay q first pending Init Domain Trace.
 destruct pending as[tag|].
 - exists tag. exact(conj Logic.eq_refl(proj1 Good)).
 - destruct Good as[Idle|Need].
   + have No:=FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Idle. by rewrite No in Enq.
   + have No:=IMCCachePendingNoneConditions.IMCCachePendingNoneConditions.need_blocks_enqueue choices initial whole current records Run Need. by rewrite No in Enq.
Qed.
Theorem acceptance_has_no_pending choices reset_sample initial whole current records cache relay q first pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 history choices initial whole current cache relay q first pending ->
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->pending=None.
Proof.
 move=>Init Domain Run Trace Accepted. have Good:=invariant choices reset_sample initial whole current cache relay q first pending Init Domain Trace.
 destruct pending as[tag|];last reflexivity.
 have Idle:=IMCFetchAcceptedIdleSeed.IMCFetchAcceptedIdleSeed.actual_accepted_idle choices reset_sample initial whole current records Init Domain Run Accepted.
 exfalso. exact(proj1(proj2 Good)Idle).
Qed.
End IMCFetchActivePendingHistory.
