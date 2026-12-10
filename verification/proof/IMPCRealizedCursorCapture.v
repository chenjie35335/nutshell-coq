From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestChainHistory IBFIdleNoFireActualStep IBFCarryPCInputValid IBFWaitingFirstConsumer IBFWaitingPCRHold IMFetchRequestNoPopAnchor IMFetchNextInputSpan CFNoCaptureControlFacts FetchResetAliases FetchRedirectCancellation IBFHalfwordPCContract IMPCJointInvariantDraft.
From NutProof Require IMFetchRequestConsumeAnchor IBFIdleRetainedNoForcePCStep IBFExtraWaitingPCSources IMIdleOddHeadEpoch.
Module IMPCRealizedCursorCapture.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module Flow:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module PCR:=IBFWaitingPCRHold.IBFWaitingPCRHold.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module N:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem actual_pc choices reset_sample initial whole current records cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->H.history choices initial whole current cache relay q seed pending ->
 J.cursor_realized choices current q pending claim ->F.capturing(A.lane_store(P.actual choices current)) ->
 low 39(Store.acc 51299%num(A.lane_store(P.actual choices current)))=low 39(J.next_cf_pc claim).
Proof.
 move=>Init Domain Run Trace Cursor Capture.
 have[_[_[_[Input[Mask[Reset[QueueReset QueueFlush]]]]]]]:=F.actual_capture choices initial whole current records Run Domain Capture.
 have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false by rewrite Input.
 destruct claim as[anchor|anchor offset|saved anchor jump|architectural raw].
 - have[State Chain]:=Cursor.
   have PC:=IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor Init Domain Trace Chain Active.
   by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc(P.actual choices current)State Mask)PC.
 - have[State[Offset Chain]]:=Cursor.
   have PC:=IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor Init Domain Trace Chain Active.
   rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(P.actual choices current)State Mask)Offset PC.
   by rewrite IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.low_three(low_low _(leqnn 3)).
 - have[State[Value Chain]]:=Cursor.
   have Waiting:PCR.waiting(A.lane_store(P.actual choices current)).
   { destruct jump;[right|left];exact State. }
   have PC:=PCR.emission choices initial whole current current(PCR.here choices initial whole current)Waiting Mask.
   by rewrite PC Fit.fit_uint_low Value.
 - have[State[Valid[Odd Value]]]:=Cursor.
   have Clear:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.uncanceled(P.actual choices current)QueueReset QueueFlush.
   exfalso. exact(IMIdleOddHeadEpoch.IMIdleOddHeadEpoch.no_capture choices initial whole current records Run Domain State Odd Clear Capture).
Qed.
Print Assumptions actual_pc.
End IMPCRealizedCursorCapture.
