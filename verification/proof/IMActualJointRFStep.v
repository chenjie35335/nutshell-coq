From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMAUIPCJointActualRFStep IMJumpJointActualRFStep IMActualAllLoadsLinkStep JumpPCRFJointFrontier IMSelectedAllLoadsActualRFStep IMDispatchWellformed IMActualKnownLinkStep IMStrictLinkedCheckerWindow IMKnownDispatchPolicy IMNoExceptionActualPoint IMNoExceptionSelectedArithmeticWB ReferenceIMActualSelection ActualReferenceReset EXTokenHistoryValidity EXFunctionHistoryRaw RFPhaseIdlePreservation.
Module IMActualJointRFStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module W:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.
Module K:=IMKnownDispatchPolicy.IMKnownDispatchPolicy.
Module X:=IMActualInstructionDispatch.IMActualInstructionDispatch.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module MQ:=MemoryQueueHistory.MemoryQueueHistory.
Module Data:=LoadDataQueueContents.LoadDataQueueContents.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Legacy:=RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Module Known:=IMActualKnownLinkStep.IMActualKnownLinkStep.
Module Loads:=IMSelectedAllLoadsActualRFStep.IMSelectedAllLoadsActualRFStep.
Module Joined:=IMActualAllLoadsLinkStep.IMActualAllLoadsLinkStep.
Module J:=JumpPCRFJointFrontier.JumpPCRFJointFrontier.
Module U:=IMAUIPCJointActualRFStep.IMAUIPCJointActualRFStep.
Module Jump:=IMJumpJointActualRFStep.IMJumpJointActualRFStep.
(* All 65 IM instructions are concretely handled at a true next edge.
   Joint is the internal simultaneous RF/WB-PC induction state. No whole-run
   preservation or generated endpoint is claimed by this local theorem. *)
Theorem actual_step choices inputs initial before after records events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 J.joint(P.actual choices before)(P.tokens choices before) ->
 T.checker_token(P.tokens choices after)=Some owner ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 K.div_boundary(A.lane_store(P.actual choices after)) ->RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger Joint Slot Reset DivBoundary.
 have Result:=Joined.actual_step choices inputs initial before after records events owner Initialize Along Domain Past Link Evaluate Ledger(proj1 Joint)Slot Reset DivBoundary.
 destruct Result as[Related|[row[n[Entry Active]]]];first exact Related.
 have Bound:=IMDispatchWellformed.IMDispatchWellformed.entry row(X.DPC n)Entry.
 destruct n as[|[|[|n]]];last discriminate Bound.
 - exact(U.actual_joint_rf_step choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Joint Slot Active Reset).
 - exact(Jump.actual_joint_rf_step Jump.Direct choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Joint Slot Active Reset).
 - exact(Jump.actual_joint_rf_step Jump.Indirect choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Joint Slot Active Reset).
Qed.
Print Assumptions actual_step.
End IMActualJointRFStep.
