From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMExtraSixSequentialConsume IMWait2RequestAnchorSpan IMWait2RetainedResumeCompatibility IMCFCaptureControlFacts.
Module IMWait2SequentialResumeCause.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module W:=IBFWaitingPCRHold.IBFWaitingPCRHold.
Lemma saved_span choices initial whole first current:
 Path.span choices initial whole first current ->W.span choices initial whole first current.
Proof.
 move=>Span. induction Span as[current|first before after records Span IH Run Link State Clear].
 - exact(W.here choices initial whole current).
 - apply(W.step choices initial whole first before after records IH Run Link). left. exact State.
Qed.
(* The incompatibility test is tied to the real Extra6 producer and its
   actual uncanceled Wait2 consumer, rather than an arbitrary reached raw
   packet. Queue identity and the retained-input anchor are reconstructed. *)
Theorem actual_resume_iff choices reset_sample initial whole cursor first before after
 cursor_records before_records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole cursor cursor_records ->
 H.history choices initial whole cursor cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole cursor first ->
 Store.acc 51294%num(A.lane_store(P.actual choices cursor))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(P.actual choices cursor))=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store(P.actual choices cursor))=[::false] ->
 Store.acc 46570%num(A.lane_store(P.actual choices cursor))=[::true] ->
 nth false(Store.acc 46500%num(A.lane_store(P.actual choices cursor)))3=true ->
 Store.acc 46399%num(A.lane_store(P.actual choices cursor))=[::false] ->
 Store.acc 46316%num(A.lane_store(P.actual choices cursor))=[::false] ->
 Path.span choices initial whole first before ->S.execution choices initial whole before before_records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 2 ->
 C.cancel(A.lane_store(P.actual choices after))=false ->
 (Store.acc 51299%num(A.lane_store(P.actual choices after))=
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store(P.actual choices before)))(from_nat 3 4)) <->
 extract 38 3(Store.acc 46564%num(A.lane_store(P.actual choices cursor)))=
 succB(extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices cursor))))).
Proof.
 move=>Init Domain CursorRun Trace Enter State Offset Ordinary Input SeqBit Reset Flush Span Run Link Capture Waiting Clear.
 have Produced:=IMExtraSixSequentialConsume.IMExtraSixSequentialConsume.actual_step choices reset_sample initial whole cursor first cursor_records cache relay q seed pending Init Domain CursorRun Trace Enter State Offset Ordinary Input SeqBit Reset Flush.
 destruct Produced as(Overwrite & Saved & Next & c1 & r1 & q1 & p1 & Trace1 & Chain1 & Later).
 have Histories:=Path.preserve choices reset_sample initial whole first before _ Init Domain Span c1 r1 q1 seed p1 Trace1 Chain1.
 destruct Histories as(c2 & r2 & q2 & p2 & Trace2 & Chain2).
 have[V0[R0[O0[IV0 Rest]]]]:=F.actual_capture choices initial whole before before_records Run Domain Capture.
 have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false by rewrite IV0.
 have InputPC:=Later before Span Active.
 have Uncanceled:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.uncanceled(P.actual choices cursor)Reset Flush.
 have CursorActive:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices cursor)))=false by rewrite Input.
 have[_[Mask[_ ResetIBF]]]:=IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.hot_controls(P.actual choices cursor)CursorActive Uncanceled.
 have Result:=IMWait2RetainedResumeCompatibility.IMWait2RetainedResumeCompatibility.actual_resume choices reset_sample initial whole cursor first before after before_records c2 r2 q2 seed p2 Init Domain Run Trace2 Enter State Offset Ordinary Input Mask ResetIBF(saved_span choices initial whole first before Span)Link Capture Waiting Clear.
 destruct Result as(NS & NR & IV & Held & Prediction & Compatible).
 by rewrite InputPC in Compatible.
Qed.
Print Assumptions saved_span.
Print Assumptions actual_resume_iff.
End IMWait2SequentialResumeCause.
