From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCHeadExpectedCursorStep IMCPCNetHeadView.
Module IMCPCNetExpectedCursorStep.
















Theorem actual_from_observed_head choices inputs initial before after records
 (joint:IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (forall c rest owner,IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ joint=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ joint)) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.reference_match choices after(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ joint)(IMCPCJointHeadInterface.IMCPCJointHeadInterface.last_retired _ _ _ _ joint)).1.
Proof.
 move=>Init Domain Run Link Eval Good Bank.
 exact(IMCPCHeadExpectedCursorStep.IMCPCHeadExpectedCursorStep.actual_from_joint choices inputs initial before after records
 (IMCPCNetHeadView.IMCPCNetHeadView.view_of choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before joint)Init Domain Run Link Eval
 (IMCPCNetHeadView.IMCPCNetHeadView.compatible_from_observed_head choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before joint Good)Bank).
Qed.
End IMCPCNetExpectedCursorStep.
