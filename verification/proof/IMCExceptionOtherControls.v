From NutProof Require IMCExceptionStatusNext.
From NutProof Require IMCExceptionReturnAddress.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRActivePortInputs CSRReturnAddressControl CSRReturnAddressBindings CSRSoftwareWriteBaseZero MscratchWriteOwnerSignal MscratchPhaseControl EXTokenHistoryValidity EXFunctionHistoryRaw EXFunctionPacketOrigin EXMemoryPendingFlowExecution LoadSynchronizedReceiptExecution FrontendIMCLegalInstructionDomain LoRunPrefixSamples.
From NutProof Require IMCExceptionInstructionRun.
Module IMCExceptionOtherControls.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Ltac member:=apply CSRReturnAddressBindings.CSRReturnAddressBindings.pending;unfold CSRReturnAddressBindings.CSRReturnAddressBindings.statements;let rec walk:=first[left;reflexivity|right;walk]in walk.
Theorem other_controls choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 IMCExceptionStatusNext.IMCExceptionStatusNext.dut_other_controls(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain Execution Reset Trap.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial _ current records Execution.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.

 have Pair:=IMCExceptionInstructionRun.IMCExceptionInstructionRun.actual_nonwrite choices _ initial _ Init Domain current records Execution.
 have NoWrite:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Pair.
 have MWrite:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)43890%num 43804%num 43901%num ltac:(member)NoWrite.
 have SWrite:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)43946%num 43804%num 43957%num ltac:(member)NoWrite.
 have Returns:is_zero(Store.acc 42818%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true /\is_zero(Store.acc 42916%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true /\is_zero(Store.acc 43018%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
 { case Port:(is_zero(Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
   - have MR:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)42818%num 41543%num 43117%num ltac:(member)Port.
     have SR:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)42916%num 41543%num 43119%num ltac:(member)Port.
     have UR:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)43018%num 41543%num 43120%num ltac:(member)Port.
     exact(conj MR(conj SR UR)).
   - have[Unit[Valid Flush]]:=CSRActivePortInputs.CSRActivePortInputs.actual_inputs(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Port.
     have[EX _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
     rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in EX.
     case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=>[owner|]in EX;last discriminate EX.
     have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ Origin owner Slot.
     have GlobalReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
     { rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)). exact Reset. }
     have Address:=IMCExceptionReturnAddress.IMCExceptionReturnAddress.actual_fu3_address MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner issue Init Domain History Slot At GlobalReset Flush Trap Unit.
     exact(CSRReturnAddressControl.CSRReturnAddressControl.address_not_return(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Address). }
 destruct Returns as[MRet[SRet URet]]. exact(conj MRet(conj SRet(conj URet(conj MWrite SWrite)))).
Qed.
Print Assumptions other_controls.
End IMCExceptionOtherControls.
