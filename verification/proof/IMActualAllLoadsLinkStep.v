From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMSelectedAllLoadsActualRFStep IMDispatchWellformed IMActualKnownLinkStep IMStrictLinkedCheckerWindow IMKnownDispatchPolicy IMNoExceptionActualPoint IMNoExceptionSelectedArithmeticWB ReferenceIMActualSelection ActualReferenceReset EXTokenHistoryValidity EXFunctionHistoryRaw RFPhaseIdlePreservation.
Module IMActualAllLoadsLinkStep.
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
Lemma load_guard n:n<7 ->X.guard(X.DLoad n)=ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard n.
Proof.
 move=>Bound. destruct n as[|[|[|[|[|[|[|n]]]]]]];try reflexivity. discriminate Bound.
Qed.
Definition pending_at {choices}(after:P.point choices):Prop:=exists row n,List.In(row,X.DPC n)X.catalogue /\is_zero(Store.acc(X.guard(X.DPC n))(A.lane_store(P.actual choices after)))=false.
Theorem actual_step choices inputs initial before after records events owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 (is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 T.checker_token(P.tokens choices after)=Some owner ->is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->
 K.div_boundary(A.lane_store(P.actual choices after)) ->RF.state_relation(V.view_state(P.actual choices after)) \/pending_at after.
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger Previous Slot Reset DivBoundary.
 have Result:=Known.actual_step choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Previous Slot Reset DivBoundary.
 destruct Result as[Related|[row[code[Entry[Active Pending]]]]];first by left.
 have Well:=IMDispatchWellformed.IMDispatchWellformed.entry row code Entry.
 destruct code as [op | op | op | op | op | op | n | n | | n | n | n];try discriminate Pending.
 - left.
   have LoadActive:is_zero(Store.acc(ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard n)(A.lane_store(P.actual choices after)))=false by rewrite -(load_guard n Well).
   exact(Loads.actual_joint_step n choices inputs initial before after records events Initialize Along Domain Past Link Evaluate Ledger Previous Well LoadActive Reset).
 - right. exists row,n. exact(conj Entry Active).
Qed.
Print Assumptions actual_step.
End IMActualAllLoadsLinkStep.
