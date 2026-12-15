From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionExecutionFrame IMCExceptionOrdinaryPCExpectedCursorActualStep.
Module IMCExceptionExpectedHead.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.
Theorem next choices inputs initial before after records
 (old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 (forall c rest owner,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 reference_match choices after
   (advance choices before after
    (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ (joint _ _ _ _ old))
    (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.last_retired _ _ _ _ _ (joint _ _ _ _ old))).1.
Proof.
 move=>Init LocalStep Run Link Eval Clear Good Bank.
 pose state:=joint _ _ _ _ old.
 apply (IMCExceptionOrdinaryPCExpectedCursorActualStep.IMCExceptionOrdinaryPCExpectedCursorActualStep.actual_from_bank
    choices inputs initial before after records _ _ Init LocalStep Run Link Eval
    (IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected_reference _ _ _ _ _ state));last exact Bank.
 move=> owner receipt Retire Receipt.
 have Checker:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner
   by rewrite (IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens _ _ _ _ _ Link).
 have Future:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Run Link Eval.
 have Observed:wb_observed choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before owner.
 { exists after. eexists. exact(conj Future(conj Link(conj Checker Clear))). }
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token (tokens choices before)=Some owner.
 { unfold retire_owner in Retire.
   case R:(is_zero (Store.acc 7922%num (ActualRegisterLane.ActualRegisterLane.lane_store (actual choices before))))
     in Retire;first exact Retire. discriminate Retire. }
 have [c [rest [Shape [Stage PC]]]]:=IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.writeback_source _ _ _ _ _ state owner WB.
 have Owner:cell_owner c=Some owner by rewrite /cell_owner Stage.
 have Head:=Good c rest owner Shape Owner Observed.
 unfold actual_receipt in Receipt.
 case At:(stores choices before owner)=>[issue|] in Receipt;last discriminate Receipt.
 move:Receipt=>[= <-]. exact(Logic.eq_trans PC Head).
Qed.
End IMCExceptionExpectedHead.
