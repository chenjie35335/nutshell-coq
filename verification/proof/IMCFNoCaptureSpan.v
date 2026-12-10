From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchNextInputSpan IBFWaitingFirstConsumer IMCFCaptureControlFacts.
Module IMCFNoCaptureSpan.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module N:=IMFetchNextInputSpan.IMFetchNextInputSpan.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Inductive span choices initial whole:P.point choices->P.point choices->Prop:=
| same:forall current,span choices initial whole current current
| step:forall first before after records,
 span choices initial whole first before ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 ~F.capturing(A.lane_store(P.actual choices before)) ->span choices initial whole first after.
Theorem trans choices initial whole first middle last:
 span choices initial whole first middle ->span choices initial whole middle last ->span choices initial whole first last.
Proof.
 move=>Left Right. induction Right as[current|middle before after records Right IH Run Link NoCapture];first exact Left.
 exact(step choices initial whole first before after records(IH Left)Run Link NoCapture).
Qed.
Theorem input_quiet choices initial whole first current:
 D.domain choices initial whole ->N.quiet choices initial whole first current ->span choices initial whole first current.
Proof.
 move=>Domain Path. induction Path as[current|first before after records Path IH Run Link Eval NoInput Clear];first exact(same choices initial whole current).
 apply(step choices initial whole first before after records IH Run Link).
 move=>Capture. have[_[_[_[Input _]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 rewrite Input in NoInput. discriminate NoInput.
Qed.
Theorem waiting_quiet choices initial whole first current:
 W.quiet choices initial whole first current ->span choices initial whole first current.
Proof.
 move=>Path. induction Path as[current|first before after records Path IH Run Link Eval Reset Flush NoCapture];first exact(same choices initial whole current).
 apply(step choices initial whole first before after records IH Run Link).
 move=>[_[_ Capture]]. by rewrite NoCapture in Capture.
Qed.
Theorem segment_start_run choices initial whole first current:
 W.segment choices initial whole first current ->exists records,S.execution choices initial whole first records.
Proof.
 move=>Path. induction Path as[current records Run|first before after records Path IH Run Link Eval].
 - by exists records.
 - exact IH.
Qed.
Print Assumptions input_quiet.
Print Assumptions waiting_quiet.
End IMCFNoCaptureSpan.
