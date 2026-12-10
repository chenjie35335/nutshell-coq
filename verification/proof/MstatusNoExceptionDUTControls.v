From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRActivePortInputs CSRReturnAddressControl CSRReturnAddressBindings IMNoExceptionCSRReturnAddress IMNoExceptionTrapClear MstatusNoExceptionPairedRun DUTPMPIMStrictRun CSRSoftwareWriteBaseZero MscratchWriteOwnerSignal MscratchPhaseControl EXTokenHistoryValidity EXFunctionHistoryRaw EXFunctionPacketOrigin EXMemoryPendingFlowExecution LoadSynchronizedReceiptExecution IMNoExceptionExecutionDomain LoRunPrefixSamples.
Module MstatusNoExceptionDUTControls.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module B:=CSRReturnAddressBindings.CSRReturnAddressBindings.
Module Z:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts C.pending C.type_env TE.vtyp R.eval_module.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Theorem actual_quiet choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 41544%num(A.lane_store(P.actual choices current)))=true ->
 MstatusNoExceptionPairedRun.MstatusNoExceptionPairedRun.dut_quiet(A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain Execution Reset.
 have Actual:=S.actual_execution choices initial _ current records Execution.
 have History:=EF.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)Actual.
 have Pipeline:=H.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Trap:=IMNoExceptionTrapClear.IMNoExceptionTrapClear.actual_trap_clear choices _ initial _ Init Domain current records Execution Reset.
 have Pair:=DUTPMPIMStrictRun.DUTPMPIMStrictRun.actual_nonwrite choices _ initial _ Init(D.im_domain choices initial _ Domain)current records Execution.
 have NoWrite:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path(P.actual choices current)Pair.
 have MWrite:=Z.node_band_zero_left(P.actual choices current)43890%num 43804%num 43901%num ltac:(member)NoWrite.
 have SWrite:=Z.node_band_zero_left(P.actual choices current)43946%num 43804%num 43957%num ltac:(member)NoWrite.
 have Returns:is_zero(Store.acc 42818%num(A.lane_store(P.actual choices current)))=true /\is_zero(Store.acc 42916%num(A.lane_store(P.actual choices current)))=true /\is_zero(Store.acc 43018%num(A.lane_store(P.actual choices current)))=true.
 { case Port:(is_zero(Store.acc 41543%num(A.lane_store(P.actual choices current)))).
   - have MR:=Z.node_band_zero_left(P.actual choices current)42818%num 41543%num 43117%num ltac:(member)Port.
     have SR:=Z.node_band_zero_left(P.actual choices current)42916%num 41543%num 43119%num ltac:(member)Port.
     have UR:=Z.node_band_zero_left(P.actual choices current)43018%num 41543%num 43120%num ltac:(member)Port.
     exact(conj MR(conj SR UR)).
   - have[Unit[Valid Flush]]:=CSRActivePortInputs.CSRActivePortInputs.actual_inputs(P.actual choices current)Port.
     have[EX _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)_(V.view_root(P.actual choices current)).
     rewrite /T.active Valid in EX.
     case Slot:(T.ex_token(P.tokens choices current))=>[owner|]in EX;last discriminate EX.
     have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ Origin owner Slot.
     have GlobalReset:is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true.
     { rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal(P.actual choices current)). exact Reset. }
     have Address:=IMNoExceptionCSRReturnAddress.IMNoExceptionCSRReturnAddress.actual_fu3_address MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)(P.previous choices current)(P.inputs choices current)(P.actual choices current)owner issue Init Domain History Slot At GlobalReset Flush Unit.
     exact(CSRReturnAddressControl.CSRReturnAddressControl.address_not_return(P.actual choices current)Address). }
 destruct Returns as[MRet[SRet URet]]. exact(conj Trap(conj MRet(conj SRet(conj URet(conj MWrite SWrite))))).
Qed.
End MstatusNoExceptionDUTControls.
Print Assumptions MstatusNoExceptionDUTControls.actual_quiet.
