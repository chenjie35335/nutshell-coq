From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXMemoryReportExecutionAncestor EXWBCheckerTokenStep IMCFetchActivePendingStep IMCNoExceptionExecutionDomain IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExecutionNormalRedirectWitness IMCPCExpectedCursorLedger IMCPCGeneratedCausalLedger IMCPCHeadActualOwnerPC IMCPCJointInvariantDraft IMCPCJointSchema IMCPCReceiptCausalProvenance IMCRedirectActualReceipt IMCRedirectEvenReceipt LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge RFPhaseCorrespondence.

Module IMCPCExecutionNormalNetRedirectWitness.
Theorem actual_step_witness choices inputs initial before after records
 (state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 (forall c rest owner,IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state))) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 exists result:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) after,
 IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ result)=[::] /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ result))=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) /\
 (IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ result),IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ result))=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.advance choices before after(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state))(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)) /\
 IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ result=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state).

Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Good Bank.
 have[owner[receipt[Retire[Receipt More]]]]:=IMCRedirectActualReceipt.IMCRedirectActualReceipt.actual_receipt choices inputs initial before records Past Clear Redirect.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner.
 { unfold IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner in Retire. case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Retire;last discriminate Retire. exact Retire. }
 have[c[rest[Cells0[Stage PC]]]]:=IMCPCJointSchema.IMCPCJointSchema.writeback_source _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)owner WB.
 have Owner:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner Stage.
 have Observed:=IMCPCHeadActualOwnerPC.IMCPCHeadActualOwnerPC.actual_observation choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records owner Past Link Eval Clear AfterClear WB.
 have OwnerPC:=Logic.eq_trans PC(Good c rest owner Cells0 Owner Observed).
 have EvenReceipt:forall other receipt0,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some other ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before other=Some receipt0 ->lsb(low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=false ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt0=low 39(Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
 { move=>other receipt0 Retire0 Receipt0 Even. exact(IMCRedirectEvenReceipt.IMCRedirectEvenReceipt.actual_even choices inputs initial before records other receipt0 Init Domain Past Retire0 Receipt0 Redirect Even). }
 have[next[Cells[Pending[Plain[NextPC Advance]]]]]:=IMCPCExecutionNormalRedirectWitness.IMCPCExecutionNormalRedirectWitness.actual_joint_with_even_receipt choices inputs initial before after records
 (IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)
 Init Domain Past Link Eval Clear AfterClear FetchClear Redirect OwnerPC Bank EvenReceipt.
 have Canceled:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=true by rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel/IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store Redirect /= orbT.
 exact(IMCPCExecutionNormalRedirectWitness.IMCPCExecutionNormalRedirectWitness.assemble_witness choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after records state next Past Link Eval Canceled Cells Pending Plain NextPC Advance).
Qed.
Theorem actual_step choices inputs initial before after records
 (state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 is_zero(Store.acc 46594%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 (forall c rest owner,IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state))) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 inhabited(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after).
Proof.
 move=>Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Good Bank.
 have[next _]:=actual_step_witness choices inputs initial before after records state Init Domain Past Link Eval Clear AfterClear FetchClear Redirect Good Bank.
 exact(inhabits next).
Qed.
End IMCPCExecutionNormalNetRedirectWitness.
