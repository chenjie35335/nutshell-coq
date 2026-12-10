From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointInvariantV2 IMIdleOddAnchorSpan IMRedirectCursorStep IMPCJointSchema IMWait2RequestAnchorSpan IMExtraSixRequestFirstCF IMNoExceptionActualPoint IMIdleWaitingCursor.
From NutProof Require IMPCConcreteCausalLedger.
From NutProof Require IMPCActualCausalRoutes IMPCReceiptCausalProvenance.
Module IMPCExecutionCaptureChain.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module K:=IMPCJointSchema.IMPCJointSchema.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Gen:=IMPCReceiptCausalProvenance.IMPCReceiptCausalProvenance.
Theorem capture_append choices initial whole before after records expected cells oldcursor newcursor debts newdebts:
 S.execution choices initial whole before records ->F.capturing(A.lane_store(P.actual choices before)) ->
 low 39(Store.acc 51299%num(A.lane_store(P.actual choices before)))=low 39 oldcursor ->
 K.cells_from(Gen.instance choices initial whole before)expected cells oldcursor debts ->
 let captured:=J.CFCell(P.cycle choices before)(A.lane_store(P.actual choices before))J.Buffered debts in
 K.cells_from(Gen.instance choices initial whole after)(J.cell_prediction captured)[::]newcursor newdebts ->
 K.cells_from(Gen.instance choices initial whole after)expected(cells++[::captured])newcursor newdebts.
Proof.
 move=>Run Capture PC Chain /= TailNext.
 elim:cells expected Chain=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + split;last exact TailNext. left. change(low 39(Store.acc 51299%num(A.lane_store(P.actual choices before)))=low 39 expected). by rewrite PC -Equal.
   + split;last exact TailNext. right. exists cause. split;first exact Member. split;first exact Bad.
     exact(Gen.capture_transfer choices initial whole before records expected oldcursor cause J.Buffered debts Explains Run Capture PC).
   + exfalso. exact(IMPCActualCausalRoutes.IMPCActualCausalRoutes.blocked_no_capture choices initial whole before records expected oldcursor Blocked Run Capture).
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Print Assumptions capture_append.
End IMPCExecutionCaptureChain.
