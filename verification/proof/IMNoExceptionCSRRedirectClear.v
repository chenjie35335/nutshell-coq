From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRNoExceptionSystemFlags CSRNoExceptionRedirectControl CSRSretSelectionGates CSRSretSelectionBindings MscratchWritePrivilegeSignal ALUNormalResolvedPriority DUTTrapRedirect DUTTrapRedirectBindings ReferenceImmediateMuxSemantics.
From NutProof Require CSRNoExceptionRedirectPhysical MstatusNoExceptionDUTControls CSRActivePortInputs CSRInstructionValidPortGate CSRInstructionValidBindings IMNoExceptionCSRReturnAddress.
From NutProof Require IMPrivilegeReachable.
Module IMNoExceptionCSRRedirectClear.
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
Module Physical:=CSRNoExceptionRedirectPhysical.CSRNoExceptionRedirectPhysical.
Module I:=CSRInstructionValidPortGate.CSRInstructionValidPortGate.
Theorem actual_zero_with_privilege choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 (exists priv,List.In priv[::0;1;3] /\Store.acc 41960%num(A.lane_store(P.actual choices current))=from_nat 2 priv) ->
 is_zero(Store.acc 41764%num(A.lane_store(P.actual choices current)))=true.
Proof.
 move=>Init Domain Execution Core[priv[Kind Priv]].
 have Reset:is_zero(Store.acc 41544%num(A.lane_store(P.actual choices current)))=true by rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal(P.actual choices current)).
 have Actual:=S.actual_execution choices initial _ current records Execution.
 have History:=EF.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)Actual.
 have Pipeline:=H.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Trap:=IMNoExceptionTrapClear.IMNoExceptionTrapClear.actual_trap_clear choices _ initial _ Init Domain current records Execution Reset.
 case Port:(is_zero(Store.acc 41543%num(A.lane_store(P.actual choices current)))).
 - exact(ALUNormalResolvedPriority.ALUNormalResolvedPriority.non_csr_redirect(P.actual choices current)Port Trap).
 - have[Unit[Valid Flush]]:=CSRActivePortInputs.CSRActivePortInputs.actual_inputs(P.actual choices current)Port.
   have[EX _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)_(V.view_root(P.actual choices current)).
   rewrite /T.active Valid in EX.
   case Slot:(T.ex_token(P.tokens choices current))=>[owner|]in EX;last discriminate EX.
   have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ Origin owner Slot.
   have Address:=IMNoExceptionCSRReturnAddress.IMNoExceptionCSRReturnAddress.actual_fu3_address MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)(P.previous choices current)(P.inputs choices current)(P.actual choices current)owner issue Init Domain History Slot At Core Flush Unit.
   have ActualValid:is_zero(Store.acc 41496%num(A.lane_store(P.actual choices current)))=false.
   { case ValidCSR:(is_zero(Store.acc 41496%num(A.lane_store(P.actual choices current))));last reflexivity.
     have[Inactive _]:=I.inactive_ports(P.actual choices current)ValidCSR.
     rewrite Inactive in Port. discriminate Port. }
   have Clear:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.dut_clear choices initial _ current records Domain Execution.
   have NoRaise:=Clear Core ActualValid.
   have TPort:=CSRSretSelectionGates.CSRSretSelectionGates.field_type(P.actual choices current)41543%num(Fuint 1)ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
   have[port PortValue]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit(P.actual choices current)41543%num 41542%num ltac:(apply CSRInstructionValidBindings.CSRInstructionValidBindings.pending;cbn[CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto)TPort.
   have PortWord:Store.acc 41543%num(A.lane_store(P.actual choices current))=[::true].
   { destruct port;first exact PortValue. rewrite PortValue in Port. discriminate Port. }
   destruct Address as[Zero|One].
   + exact(Physical.actual_clear(P.actual choices current)false priv Kind Zero Priv PortWord NoRaise Trap).
   + exact(Physical.actual_clear(P.actual choices current)true priv Kind One Priv PortWord NoRaise Trap).
Qed.
Theorem actual_clear choices inputs initial current records:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 Store.acc 41764%num(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>Init Domain Execution Core.
 have Modes:=IMPrivilegeReachable.IMPrivilegeReachable.actual_modes choices inputs initial current records Init Domain Execution.
 have Priv:exists priv,List.In priv[::0;1;3] /\Store.acc 41960%num(A.lane_store(P.actual choices current))=from_nat 2 priv.
 { destruct Modes as[Zero|Machine].
   - exists 0. exact(conj(or_introl Logic.eq_refl)Zero).
   - exists 3. exact(conj(or_intror(or_intror(or_introl Logic.eq_refl)))Machine). }
 have Clear:=actual_zero_with_privilege choices inputs initial current records Init Domain Execution Core Priv.
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit(P.actual choices current)41764%num 42044%num
 ltac:(apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto)
 (DUTTrapRedirect.DUTTrapRedirect.bit_type(P.actual choices current)41764%num(erefl true)).
 destruct bit;last exact Word. rewrite Word in Clear. discriminate Clear.
Qed.
Print Assumptions actual_clear.
End IMNoExceptionCSRRedirectClear.
