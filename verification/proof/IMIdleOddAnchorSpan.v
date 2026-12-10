From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMIdleOddHeadEpoch IMIdleWaitingCursor IBFIdleInvalidHold IMFetchNextInputSpan IMFetchRequestConsumeAnchor.
Module IMIdleOddAnchorSpan.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module I:=IMIdleWaitingCursor.IMIdleWaitingCursor.
Module N:=IMFetchNextInputSpan.IMFetchNextInputSpan.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 J.cursor_realized choices before q pending(J.AwaitInput anchor) ->lsb anchor=true ->
 C.cancel(A.lane_store(P.actual choices before))=false ->
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1(J.AwaitInput anchor).
Proof.
 move=>Init Domain Run Trace Link[State Chain]Odd Clear.
 have[QueueReset[QueueFlush Mask]]:=IMIdleOddHeadEpoch.IMIdleOddHeadEpoch.controls(P.actual choices before)Clear.
 have[input Input]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit(P.actual choices before)46570%num 46569%num
 ltac:(apply(DUTIBFControlFields.DUTIBFControlFields.connection_pending 15596);cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Facts:(is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=true \/Store.acc 46318%num(A.lane_store(P.actual choices before))=[::false]) /\
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 0.
 { destruct input.
   - have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false by rewrite Input.
     have PC:=N.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
     have RawOdd:lsb(Store.acc 46566%num(A.lane_store(P.actual choices before)))=true by rewrite PC.
     destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
     have[Ready Next]:=IBFIdleOddPacketStall.IBFIdleOddPacketStall.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State RawOdd Input Mask.
     exact(conj(or_intror Ready)Next).
   - split;first(left;by rewrite Input).
     destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
     exact(IBFIdleInvalidHold.IBFIdleInvalidHold.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State Input). }
 have[NoPop NextState]:=Facts.
 have[c1[r1[q1[p1[After AfterChain]]]]]:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear NoPop.
 exists c1,r1,q1,p1. exact(conj After(conj NextState AfterChain)).
Qed.
Theorem preserve choices reset_sample initial whole first current anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->W.quiet choices initial whole first current ->lsb anchor=true ->
 forall cache relay q seed pending,H.history choices initial whole first cache relay q seed pending ->
 J.cursor_realized choices first q pending(J.AwaitInput anchor) ->
 exists c1 r1 q1 p1,H.history choices initial whole current c1 r1 q1 seed p1 /\J.cursor_realized choices current q1 p1(J.AwaitInput anchor).
Proof.
 move=>Init Domain Path Odd. induction Path as[current|first before after records Path IH Run Link Eval Rst Flush NoCapture];move=>cache relay q seed pending Trace Cursor.
 - exists cache,relay,q,pending. exact(conj Trace Cursor).
 - have[c1[r1[q1[p1[Before BeforeCursor]]]]]:=IH cache relay q seed pending Trace Cursor.
   exact(actual_step choices reset_sample initial whole before after records c1 r1 q1 seed p1 anchor Init Domain Run Before Link BeforeCursor Odd(I.clear_cancel choices before Rst Flush)).
Qed.
Theorem no_capture choices reset_sample initial whole current records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->H.history choices initial whole current cache relay q seed pending ->
 J.cursor_realized choices current q pending(J.AwaitInput anchor) ->lsb anchor=true ->
 ~F.capturing(A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain Run Trace[State Chain]Odd Capture.
 have[_[_[_[Input[Mask[Reset[QueueReset QueueFlush]]]]]]]:=F.actual_capture choices initial whole current records Run Domain Capture.
 have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false by rewrite Input.
 have PC:=N.actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor Init Domain Trace Chain Active.
 have RawOdd:lsb(Store.acc 46566%num(A.lane_store(P.actual choices current)))=true by rewrite PC.
 have Clear:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.uncanceled(P.actual choices current)QueueReset QueueFlush.
 exact(IMIdleOddHeadEpoch.IMIdleOddHeadEpoch.no_capture choices initial whole current records Run Domain State RawOdd Clear Capture).
Qed.
Print Assumptions actual_step.
Print Assumptions preserve.
Print Assumptions no_capture.
End IMIdleOddAnchorSpan.
