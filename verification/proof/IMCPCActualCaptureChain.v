From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCNoCaptureSpan IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCActualCausalRoutes.
Module IMCPCActualCaptureChain.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.























Theorem capture_append choices initial whole before after records expected cells oldcursor newcursor debts newdebts:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 low 39(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=low 39 oldcursor ->
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole before)expected cells oldcursor debts ->
 let captured:=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts in
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole after)(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_prediction captured)[::]newcursor newdebts ->
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole after)expected(cells++[::captured])newcursor newdebts.
Proof.
 move=>Run Capture PC Chain /= TailNext.
 elim:cells expected Chain=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + split;last exact TailNext. left. change(low 39(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=low 39 expected). by rewrite PC -Equal.
   + split;last exact TailNext. right. exists cause. split;first exact Member. split;first exact Bad.
     exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.capture_transfer choices initial whole before records expected oldcursor cause NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts Explains Run Capture PC).
   + exfalso. exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.blocked_no_capture choices initial whole before records expected oldcursor Blocked Run Capture).
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Print Assumptions capture_append.
End IMCPCActualCaptureChain.
