From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchActivePendingStep IMFetchPhysicalTagFlow.
Module IMFetchActivePendingHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module N:=IMFetchNonemptyRequestTags.IMFetchNonemptyRequestTags.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Inductive history choices initial whole:P.point choices->T.source->T.source->J.queue->P.point choices->T.source->Prop:=
| start:forall reset_inputs inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices initial whole(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None J.cleared(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)None
| step:forall before after cache relay q first pending records head enq reset,
 history choices initial whole before cache relay q first pending ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 head<4 ->Store.acc 47263%num(A.lane_store(P.actual choices before))=from_nat 2 head ->
 Store.acc 48096%num(A.lane_store(P.actual choices before))=[::enq] ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::reset] ->
 N.joint choices initial whole(P.cycle choices after)(P.previous choices after)
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay)
 (J.update q reset head enq(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)) ->
 history choices initial whole after
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay)
 (J.update q reset head enq(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache))first
 (C.advance(P.cycle choices before)(A.lane_store(P.actual choices before))pending).
Theorem physical choices initial whole current cache relay q first pending:
 history choices initial whole current cache relay q first pending ->F.flow choices initial whole current cache relay q first.
Proof.
 move=>Trace. induction Trace as[reset_inputs inputs states view Init Eval|before after cache relay q first pending records head enq reset Past IH Run Link Bound Head Enq Reset Next].
 - exact(F.start choices initial whole reset_inputs inputs states view Init Eval).
 - exact(F.step choices initial whole before after cache relay q first records head enq reset IH Run Link Bound Head Enq Reset Next).
Qed.
Theorem invariant choices reset_sample initial whole current cache relay q first pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->history choices initial whole current cache relay q first pending ->C.good choices current cache pending.
Proof.
 move=>Initialize Domain Trace. induction Trace as[reset_inputs inputs states view Init Eval|before after cache relay q first pending records head enq reset Past IH Run Link Bound Head Enq Reset Next].
 - left. have[root[Root[_ Idle]]]:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_initial_zero choices reset_inputs initial Init.
   exact(N.idle_current view(ex_intro _ root(conj Root Idle))).
 - exact(C.actual_preserve choices reset_sample initial whole before after records cache relay pending Initialize Domain Run Link IH).
Qed.
Theorem actual_prefix choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 exists cache relay q first pending,history choices initial whole current cache relay q first pending.
Proof.
 move=>Initialize Domain Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - eexists;eexists;eexists;eexists;eexists. exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[cache[relay[q[first[pending Trace]]]]]:=IH.
   have[Joint _]:=F.facts _ _ _ _ _ _ _ _(physical _ _ _ _ _ _ _ _ _ Trace).
   have[head[enq[reset[Bound[Head[Enq[Reset Next]]]]]]]:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Initialize Domain Past Link Joint.
   eexists;eexists;eexists;exists first;eexists.
   exact(step choices initial whole before after cache relay q first pending records head enq reset Trace Past Link Bound Head Enq Reset Next).
Qed.
Theorem response_has_pending choices reset_sample initial whole current records cache relay q first pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 history choices initial whole current cache relay q first pending ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=false ->
 exists tag,pending=Some tag /\cache=Some tag.
Proof.
 move=>Init Domain Run Trace Enq. have Good:=invariant choices reset_sample initial whole current cache relay q first pending Init Domain Trace.
 destruct pending as[tag|].
 - exists tag. exact(conj Logic.eq_refl(proj1 Good)).
 - destruct Good as[Idle|Need].
   + have No:=FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue(P.actual choices current)Idle. by rewrite No in Enq.
   + have No:=CachePendingNoneConditions.CachePendingNoneConditions.need_blocks_enqueue choices initial whole current records Run Need. by rewrite No in Enq.
Qed.
Theorem acceptance_has_no_pending choices reset_sample initial whole current records cache relay q first pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 history choices initial whole current cache relay q first pending ->
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted(A.lane_store(P.actual choices current)) ->pending=None.
Proof.
 move=>Init Domain Run Trace Accepted. have Good:=invariant choices reset_sample initial whole current cache relay q first pending Init Domain Trace.
 destruct pending as[tag|];last reflexivity.
 have Idle:=IMFetchAcceptedIdleSeed.IMFetchAcceptedIdleSeed.actual_accepted_idle choices reset_sample initial whole current records Init Domain Run Accepted.
 exfalso. exact(proj1(proj2 Good)Idle).
Qed.
Print Assumptions actual_prefix.
Print Assumptions response_has_pending.
Print Assumptions acceptance_has_no_pending.
End IMFetchActivePendingHistory.
