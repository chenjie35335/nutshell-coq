From NutProof Require IMCExceptionOrdinaryActualOrdinaryKnownLinkStep IMCExceptionOrdinaryKnownDispatchPolicy IMCExceptionRFSelectedAllLoadsActualRFStep IMCExceptionRFTurn.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMDispatchWellformed IMStrictLinkedCheckerWindow IMCNoExceptionActualPoint ReferenceIMActualSelection ActualReferenceReset EXTokenHistoryValidity EXFunctionHistoryRaw RFPhaseIdlePreservation.
Module IMCExceptionRFActualOrdinaryAllLoadsLinkStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma load_guard n:n<7 ->IMActualInstructionDispatch.IMActualInstructionDispatch.guard(IMActualInstructionDispatch.IMActualInstructionDispatch.DLoad n)=ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard n.
Proof.
 move=>Bound. destruct n as[|[|[|[|[|[|[|n]]]]]]];try reflexivity. discriminate Bound.
Qed.
Definition pending_at {choices}(after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=exists row n,List.In(row,IMActualInstructionDispatch.IMActualInstructionDispatch.DPC n)IMActualInstructionDispatch.IMActualInstructionDispatch.catalogue /\is_zero(Store.acc(IMActualInstructionDispatch.IMActualInstructionDispatch.guard(IMActualInstructionDispatch.IMActualInstructionDispatch.DPC n))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
Theorem actual_step choices inputs initial before after records events owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionRFTurn.IMCExceptionRFTurn.turn choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 ledger_history choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)events ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 (exists row,List.In row ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false) ->
 IMCExceptionOrdinaryKnownDispatchPolicy.IMCExceptionOrdinaryKnownDispatchPolicy.div_boundary(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) \/pending_at after.
Proof.
 move=>Initialize Along Domain Past Link Evaluate Ledger Previous Slot Reset Ordinary DivBoundary.
 have Result:=IMCExceptionOrdinaryActualOrdinaryKnownLinkStep.IMCExceptionOrdinaryActualOrdinaryKnownLinkStep.actual_step choices inputs initial before after records events owner Initialize (proj1 Domain) Past Link Evaluate Ledger Previous Slot Reset Ordinary DivBoundary.
 destruct Result as[Related|[row[code[Entry[Active Pending]]]]];first by left.
 have Well:=IMDispatchWellformed.IMDispatchWellformed.entry row code Entry.
 destruct code as [op | op | op | op | op | op | n | n | | n | n | n];try discriminate Pending.
 - left.
   have LoadActive:is_zero(Store.acc(ReferenceIMLoadSelection.ReferenceIMLoadSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false by rewrite -(load_guard n Well).
   exact(IMCExceptionRFSelectedAllLoadsActualRFStep.IMCExceptionRFSelectedAllLoadsActualRFStep.actual_joint_step n choices inputs initial before after records events Initialize Along Domain Past Link Evaluate Ledger Previous Well LoadActive Reset).
 - right. exists row,n. exact(conj Entry Active).
Qed.
End IMCExceptionRFActualOrdinaryAllLoadsLinkStep.
