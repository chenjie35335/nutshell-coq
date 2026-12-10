From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMWaitingCaptureResume IMWaitingTwoRetainedRequest IBFWaiting2SequentialPrediction FetchRedirectCancellation IMFetchActivePendingHistory.
Module IMWait2RetainedResumeCompatibility.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module W:=IBFWaitingPCRHold.IBFWaitingPCRHold.
Theorem actual_resume choices reset_sample initial whole cursor first before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole cursor first ->
 Store.acc 51294%num(A.lane_store(P.actual choices cursor))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(P.actual choices cursor))=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store(P.actual choices cursor))=[::false] ->
 Store.acc 46570%num(A.lane_store(P.actual choices cursor))=[::true] ->
 Store.acc 46488%num(A.lane_store(P.actual choices cursor))=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store(P.actual choices cursor)))=true ->
 W.span choices initial whole first before ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 2 ->
 C.cancel(A.lane_store(P.actual choices after))=false ->
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 1 /\
 Store.acc 51292%num(A.lane_store(P.actual choices after))=from_nat 3 2 /\
 Store.acc 46570%num(A.lane_store(P.actual choices after))=[::true] /\
 Store.acc 46566%num(A.lane_store(P.actual choices after))=Store.acc 46566%num(A.lane_store(P.actual choices before)) /\
 Store.acc 51298%num(A.lane_store(P.actual choices before))=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store(P.actual choices before)))(from_nat 3 4)) /\
 (Store.acc 51299%num(A.lane_store(P.actual choices after))=
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store(P.actual choices before)))(from_nat 3 4)) <->
 extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices before)))=
 succB(extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices cursor))))).
Proof.
 move=>Init Domain Run Trace Enter CursorState CursorOffset CursorOrdinary CursorInput CursorMask CursorReset Span Link Capture State Clear.
 have Flow:=H.physical _ _ _ _ _ _ _ _ _ Trace.
 have[NextState[NextOffset[NextInput[NextPC More]]]]:=IMWaitingTwoRetainedRequest.IMWaitingTwoRetainedRequest.actual_consumption choices reset_sample initial whole before after cache relay q seed records Init Domain Flow Run Link Capture State.
 have[_ Redirect]:=C.cancel_false _ Clear.
 have[_[FlushWord _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices after).
 have Flush:is_zero(Store.acc 47254%num(A.lane_store(P.actual choices after)))=true by rewrite FlushWord Redirect.
 have[_[_ Compat]]:=IMWaitingCaptureResume.IMWaitingCaptureResume.actual_wait2_compatibility choices initial whole cursor first before after records Enter CursorState CursorOffset CursorOrdinary CursorInput CursorMask CursorReset Span Run Domain Link Capture State Flush.
 rewrite NextPC in Compat.
 have[_[_[_[_[Mask _]]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 have Prediction:=IBFWaiting2SequentialPrediction.IBFWaiting2SequentialPrediction.actual_sequential(P.actual choices before)State Mask.
 exact(conj NextState(conj NextOffset(conj NextInput(conj NextPC(conj Prediction Compat))))).
Qed.
Print Assumptions actual_resume.
End IMWait2RetainedResumeCompatibility.
