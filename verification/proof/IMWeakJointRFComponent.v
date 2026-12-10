From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMWeakPCFrontier IMWeakPCWritebackStep IMPCArithmeticCapture IMDispatchWellformed IMActualInstructionDispatch IMActualJointRFStep IMActualKnownRFProgress IMAUIPCJointActualRFStep IMJumpJointActualRFStep IMActualAllLoadsLinkStep JumpPCRFJointFrontier IMSelectedAllLoadsActualRFStep IMDispatchWellformed IMActualKnownLinkStep IMStrictLinkedCheckerWindow IMKnownDispatchPolicy IMNoExceptionActualPoint IMNoExceptionSelectedArithmeticWB ReferenceIMActualSelection ActualReferenceReset EXTokenHistoryValidity EXFunctionHistoryRaw RFPhaseIdlePreservation.
Module IMWeakJointRFComponent.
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
Module Step:=IMActualJointRFStep.IMActualJointRFStep.
Module Progress:=IMActualKnownRFProgress.IMActualKnownRFProgress.
Module W:=IMWeakPCFrontier.IMWeakPCFrontier.
Module PCStep:=IMWeakPCWritebackStep.IMWeakPCWritebackStep.
Module I:=IMPCArithmeticCapture.IMPCArithmeticCapture.
Module X:=IMActualInstructionDispatch.IMActualInstructionDispatch.
Definition canonical_writes {choices}(point:P.point choices):Prop:=forall op,
 is_zero(Store.acc(I.guard op)(A.lane_store(P.actual choices point)))=false ->
 Store.acc 15936%num(A.lane_store(P.actual choices point))<>zeros 5 ->
 W.canonical39(Store.acc 14718%num(A.lane_store(P.actual choices point))).
(* Program boundaries are attached only to actual nonreset observations.
   A final unconsumed WB owner is not tested by its future instruction guard. *)
Definition observed_canonical choices inputs initial:Prop:=forall point records,
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices point)))=true ->canonical_writes point.
Definition div_admissible choices inputs initial:Prop:=forall point records,
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices point)))=true ->K.div_boundary(A.lane_store(P.actual choices point)).
Theorem initialize choices reset_inputs initial k inputs states
 (view:V.edge_view choices(F.Cycle k)initial inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 R.eval_module choices(F.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 W.weak_joint view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
Proof. exact(W.initialize choices reset_inputs initial k inputs states view). Qed.
Theorem actual_next_rf choices inputs initial before after records events:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 W.weak_joint(P.actual choices before)(P.tokens choices before) ->K.div_boundary(A.lane_store(P.actual choices after)) ->canonical_writes after ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices after)))=true ->RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger Joint DivBoundary Canonical Reset.
 case Slot:(T.checker_token(P.tokens choices after))=>[owner|].
 - have Result:=Joined.actual_step choices inputs initial before after records events owner Initialize Along Domain Past Link Evaluate Ledger(proj1 Joint)Slot Reset DivBoundary.
   destruct Result as[Related|[row[n[Entry Active]]]];first exact Related.
   have Bound:=IMDispatchWellformed.IMDispatchWellformed.entry row(X.DPC n)Entry.
   destruct n as[|[|[|n]]];last discriminate Bound.
   + exact(PCStep.actual_step I.OpAUIPC choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Joint Slot Active(Canonical I.OpAUIPC Active)Reset).
   + exact(PCStep.actual_step I.OpJAL choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Joint Slot Active(Canonical I.OpJAL Active)Reset).
   + exact(PCStep.actual_step I.OpJALR choices inputs initial before after records events owner Initialize Domain Past Link Evaluate Ledger Joint Slot Active(Canonical I.OpJALR Active)Reset).
 - exact(Progress.idle_actual_step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after events Link Evaluate Ledger(proj1 Joint)Slot Reset).
Qed.
Print Assumptions actual_next_rf.
End IMWeakJointRFComponent.
