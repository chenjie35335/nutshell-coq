From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFCaptureControlFacts CFNoCaptureControlFacts IBFWaitingConsumerStep IBFWait2ResumePCCompatibility.
Module IMWaitingCaptureResume.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module N:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.
Module W:=IBFWaitingPCRHold.IBFWaitingPCRHold.
Module H:=IBFWaitingStateHold.IBFWaitingStateHold.
Theorem actual_state choices initial whole before after records wait3:
 S.execution choices initial whole before records ->D.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=H.waiting_state wait3 ->
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2(if wait3 then 0 else 1) /\
 (wait3=false ->Store.acc 51292%num(A.lane_store(P.actual choices after))=from_nat 3 2).
Proof.
 move=>Execution Domain Link Capture State.
 have[Valid[Ready[Ordinary[Input[Mask[Reset Other]]]]]]:=F.actual_capture choices initial whole before records Execution Domain Capture.
 have Fire:(lsb(Store.acc 46226%num(A.lane_store(P.actual choices before)))&&lsb(Store.acc 46490%num(A.lane_store(P.actual choices before))))=true by rewrite Valid Ready.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 exact(IBFWaitingConsumerStep.IBFWaitingConsumerStep.actual_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 wait3 State Fire Mask Reset).
Qed.
(* Real waiting2 CF consumption supplies the resume state/offset internally.
   Packet compatibility remains a precise raw-field conclusion. *)
Theorem actual_wait2_compatibility choices initial whole cursor first before after records:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole cursor first ->
 Store.acc 51294%num(A.lane_store(P.actual choices cursor))=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store(P.actual choices cursor))=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store(P.actual choices cursor))=[::false] ->
 Store.acc 46570%num(A.lane_store(P.actual choices cursor))=[::true] ->
 Store.acc 46488%num(A.lane_store(P.actual choices cursor))=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store(P.actual choices cursor)))=true ->
 W.span choices initial whole first before ->
 S.execution choices initial whole before records ->D.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 2 ->
 is_zero(Store.acc 47254%num(A.lane_store(P.actual choices after)))=true ->
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 1 /\
 Store.acc 51292%num(A.lane_store(P.actual choices after))=from_nat 3 2 /\
 (Store.acc 51299%num(A.lane_store(P.actual choices after))=
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store(P.actual choices before)))(from_nat 3 4)) <->
 extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices after)))=
 succB(extract 38 3(Store.acc 46566%num(A.lane_store(P.actual choices cursor))))).
Proof.
 move=>Enter CursorState CursorOffset CursorOrdinary CursorInput CursorMask CursorReset Span Execution Domain Link Capture State Clear.
 have[ResumeState ResumeOffset]:=actual_state choices initial whole before after records false Execution Domain Link Capture State.
 have Offset:=ResumeOffset Logic.eq_refl.
 have[V0[R0[Ordinary[Input[Mask Other]]]]]:=F.actual_capture choices initial whole before records Execution Domain Capture.
 have ResumeMask:=N.clear_frontend_mask(P.actual choices after)Clear.
 split;first exact ResumeState. split;first exact Offset.
 exact(IBFWait2ResumePCCompatibility.IBFWait2ResumePCCompatibility.actual_resume_iff choices initial whole cursor first before after Enter CursorState CursorOffset CursorOrdinary CursorInput CursorMask CursorReset Span(or_introl State)Mask ResumeState Offset ResumeMask).
Qed.
Print Assumptions actual_wait2_compatibility.
End IMWaitingCaptureResume.
