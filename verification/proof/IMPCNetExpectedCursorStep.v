From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorActualStep IMPCJointHeadInterface PipelineResetCoherence IMStrictCheckerOwnerWindow IMPCExpectedCursorQuietStep IMPCExpectedNonBRUStep IMPCExpectedBranchStep IMPCExpectedJALStep IMPCExpectedJALRStep WBIssueStoreOrigin IMBankMemoryObservationStep.
From NutProof Require IMPCHeadExpectedCursorStep IMPCNetHeadView.
Module IMPCNetExpectedCursorStep.
Module Net:=IMPCNetHeadView.IMPCNetHeadView.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module Quiet:=IMPCExpectedCursorQuietStep.IMPCExpectedCursorQuietStep.
Module NonBRU:=IMPCExpectedNonBRUStep.IMPCExpectedNonBRUStep.
Module Branch:=IMPCExpectedBranchStep.IMPCExpectedBranchStep.
Module JAL:=IMPCExpectedJALStep.IMPCExpectedJALStep.
Module JALR:=IMPCExpectedJALRStep.IMPCExpectedJALRStep.
Module BrSource:=BranchThreeViewIndexedOperands.BranchThreeViewIndexedOperands.
Module JRSource:=IMJALRNormalizedSavedSuccessor.IMJALRNormalizedSavedSuccessor.Sources.
Module Bank:=IMBankMemoryObservationStep.IMBankMemoryObservationStep.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module RV:=RFIndexedView.RFIndexedView.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module B:=IMPCExpectedCursorActualStep.IMPCExpectedCursorActualStep.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module W:=IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Theorem actual_from_observed_head choices inputs initial before after records
 (joint:Head.view choices initial(Prefix.samples inputs)before):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 S.execution choices initial(Prefix.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (forall c rest owner,Head.cells _ _ _ _ joint=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(Head.expected _ _ _ _ joint)) ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 E.reference_match choices after(E.advance choices before after(Head.expected _ _ _ _ joint)(Head.last_retired _ _ _ _ joint)).1.
Proof.
 move=>Init Domain Run Link Eval Good Bank.
 exact(IMPCHeadExpectedCursorStep.IMPCHeadExpectedCursorStep.actual_from_joint choices inputs initial before after records
 (Net.view_of choices initial(Prefix.samples inputs)before joint)Init Domain Run Link Eval
 (Net.compatible_from_observed_head choices initial(Prefix.samples inputs)before joint Good)Bank).
Qed.
Print Assumptions actual_from_observed_head.
End IMPCNetExpectedCursorStep.
