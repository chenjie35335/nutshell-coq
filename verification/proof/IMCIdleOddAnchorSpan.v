From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCIdleOddHeadEpoch IMCIdleWaitingCursor IBFIdleInvalidHold IMCFetchNextInputSpan IMCFetchRequestConsumeAnchor.
Module IMCIdleOddAnchorSpan.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices before q pending(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) ->lsb anchor=true ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor).
Proof.
 move=>Init Domain Run Trace Link[State Chain]Odd Clear.
 have[QueueReset[QueueFlush Mask]]:=IMCIdleOddHeadEpoch.IMCIdleOddHeadEpoch.controls(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Clear.
 have[input Input]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46570%num 46569%num
 ltac:(apply(DUTIBFControlFields.DUTIBFControlFields.connection_pending 15596);cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Facts:(is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true \/Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false]) /\
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 0.
 { destruct input.
   - have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by rewrite Input.
     have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
     have RawOdd:lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true by rewrite PC.
     destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
     have[Ready Next]:=IBFIdleOddPacketStall.IBFIdleOddPacketStall.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State RawOdd Input Mask.
     exact(conj(or_intror Ready)Next).
   - split;first(left;by rewrite Input).
     destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Known].
     exact(IBFIdleInvalidHold.IBFIdleInvalidHold.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State Input). }
 have[NoPop NextState]:=Facts.
 have[c1[r1[q1[p1[After AfterChain]]]]]:=IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear NoPop.
 exists c1,r1,q1,p1. exact(conj After(conj NextState AfterChain)).
Qed.
Theorem preserve choices reset_sample initial whole first current anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole first current ->lsb anchor=true ->
 forall cache relay q seed pending,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole first cache relay q seed pending ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices first q pending(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current c1 r1 q1 seed p1 /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q1 p1(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor).
Proof.
 move=>Init Domain Path Odd. induction Path as[current|first before after records Path IH Run Link Eval Rst Flush NoCapture];move=>cache relay q seed pending Trace Cursor.
 - exists cache,relay,q,pending. exact(conj Trace Cursor).
 - have[c1[r1[q1[p1[Before BeforeCursor]]]]]:=IH cache relay q seed pending Trace Cursor.
   exact(actual_step choices reset_sample initial whole before after records c1 r1 q1 seed p1 anchor Init Domain Run Before Link BeforeCursor Odd(IMCIdleWaitingCursor.IMCIdleWaitingCursor.clear_cancel choices before Rst Flush)).
Qed.
Theorem no_capture choices reset_sample initial whole current records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput anchor) ->lsb anchor=true ->
 ~IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain Run Trace[State Chain]Odd Capture.
 have[_[_[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole current records Run Capture.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false by rewrite Input.
 have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor Init Domain Trace Chain Active.
 have RawOdd:lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true by rewrite PC.
 have Clear:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.uncanceled(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)QueueReset QueueFlush.
 exact(IMCIdleOddHeadEpoch.IMCIdleOddHeadEpoch.no_capture choices initial whole current records Run Domain State RawOdd Clear Capture).
Qed.
Print Assumptions actual_step.
Print Assumptions preserve.
Print Assumptions no_capture.
End IMCIdleOddAnchorSpan.
