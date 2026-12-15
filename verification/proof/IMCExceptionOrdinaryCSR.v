From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRNoExceptionSystemFlags CSRNoExceptionRedirectControl CSRSretSelectionGates CSRSretSelectionBindings MscratchWritePrivilegeSignal ALUNormalResolvedPriority DUTTrapRedirect DUTTrapRedirectBindings ReferenceImmediateMuxSemantics.
From NutProof Require CSRNoExceptionRedirectPhysical CSRActivePortInputs CSRInstructionValidPortGate CSRInstructionValidBindings.
From NutProof Require IMCExceptionReturnAddress IMCExceptionStatusRun IMCExceptionFaultOwnerValid.
Module IMCExceptionOrdinaryCSR.
Theorem actual_zero_with_privilege choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 (exists priv,List.In priv[::0;1;3] /\Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 priv) ->
 is_zero(Store.acc 41764%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Init Domain Trap Execution Core[priv[Kind Priv]].
 have Reset:is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true by rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial _ current records Execution.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.

 case Port:(is_zero(Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
 - exact(ALUNormalResolvedPriority.ALUNormalResolvedPriority.non_csr_redirect(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Port Trap).
 - have[Unit[Valid Flush]]:=CSRActivePortInputs.CSRActivePortInputs.actual_inputs(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Port.
   have[EX _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
   rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in EX.
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=>[owner|]in EX;last discriminate EX.
   have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ Origin owner Slot.
   have Address:=IMCExceptionReturnAddress.IMCExceptionReturnAddress.actual_fu3_address MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner issue Init Domain History Slot At Core Flush Trap Unit.
   have ActualValid:is_zero(Store.acc 41496%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false.
   { case ValidCSR:(is_zero(Store.acc 41496%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));last reflexivity.
     have[Inactive _]:=CSRInstructionValidPortGate.CSRInstructionValidPortGate.inactive_ports(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)ValidCSR.
     rewrite Inactive in Port. discriminate Port. }
   have [_ [_ [Signal _]]]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
   have NoRaise:is_zero(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
   { have Test:=Trap. rewrite Signal ActualValid in Test.
     case E:(is_zero(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first reflexivity.
     rewrite E in Test. discriminate Test. }
   have TPort:=CSRSretSelectionGates.CSRSretSelectionGates.field_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)41543%num(Fuint 1)ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
   have[port PortValue]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)41543%num 41542%num ltac:(apply CSRInstructionValidBindings.CSRInstructionValidBindings.pending;cbn[CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto)TPort.
   have PortWord:Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true].
   { destruct port;first exact PortValue. rewrite PortValue in Port. discriminate Port. }
   destruct Address as[Zero|One].
   + exact(CSRNoExceptionRedirectPhysical.CSRNoExceptionRedirectPhysical.actual_clear(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)false priv Kind Zero Priv PortWord NoRaise Trap).
   + exact(CSRNoExceptionRedirectPhysical.CSRNoExceptionRedirectPhysical.actual_clear(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)true priv Kind One Priv PortWord NoRaise Trap).
Qed.
Theorem actual_clear choices inputs initial current records:
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 Store.acc 41764%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>Startup Init Domain Trap Execution Core.
 have Reset:is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true by rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 have [Machine _]:=IMCExceptionStatusRun.IMCExceptionStatusRun.current_fixed choices inputs initial Init Domain Startup current records Execution Reset.
 have Priv:exists priv,List.In priv[::0;1;3] /\Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 priv.
 { exists 3. exact(conj(or_intror(or_intror(or_introl Logic.eq_refl)))Machine). }
 have Clear:=actual_zero_with_privilege choices inputs initial current records Init Domain Trap Execution Core Priv.
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)41764%num 42044%num
 ltac:(apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto)
 (DUTTrapRedirect.DUTTrapRedirect.bit_type(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)41764%num(erefl true)).
 destruct bit;last exact Word. rewrite Word in Clear. discriminate Clear.
Qed.
End IMCExceptionOrdinaryCSR.
