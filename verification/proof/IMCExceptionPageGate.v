From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require Import DUTMisalignmentExceptionBindings CSRNoExceptionWriterCauses CSRNoExceptionWriterBindings DUTMisalignmentException DUTPageFaultSources DUTPageFaultExceptionBindings DUTLSUPFRoute FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution ParameterizedRFTransitionCone MscratchWriteOwnerZero MscratchWriteOwnerSignal.
From NutProof Require IMCExceptionCSRIssueCapture.
From NutProof Require MInstructionCaptureFUCause DUTExceptionPayloadFaultInverse EXOwnerUnflushedInstrValid FrontendIMCLegalInstructionDomain CSRExceptionEXHistory CSRExceptionPayloadPortsBindings EXFunctionFUHistory DUTDecoderSourceFault DUTDecoderSourceFaultBindings DUTInstructionAccessFault ParameterizedRFTransitionCone EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner.
From NutProof Require CSRActivePortInputs EXTokenHistoryValidity.
From NutProof Require IMCExceptionIFaultRun.
From NutProof Require IMCExceptionIdleRun.
Module IMCExceptionPageGate.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.pending;cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.statements List.In];tauto.
Ltac pfmember:=apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto.
Ltac port_member:=apply CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.pending;cbn[CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.statements List.In];tauto.
Ltac port_type:=apply CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type;cbn[CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields List.In];tauto.
Theorem captured_pf q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 exists id source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 Store.acc 41517%num (lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc 48372%num source).
Proof.
 move=>Init History Slot At.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Local:=IMCExceptionCSRIssueCapture.IMCExceptionCSRIssueCapture.recorded_source q choices inputs initial k states tokens stores entry labels cache query output owner issue Init History At.
 destruct Local as[id[source[SourceReached[Capture[Word[FU[Fault3[Fault14[Kind Immediate]]]]]]]]].
 have Sink3:=CSRExceptionEXHistory.CSRExceptionEXHistory.same_issue_history_payload choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)3(erefl true)owner Slot.
 rewrite At in Sink3. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Sink3.
 rewrite Fault3 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Sink3.
 have PFTop:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41517%num 7990%num 1 ltac:(port_member)ltac:(port_type).
 have PFBottom:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7990%num 7642%num 1 ltac:(port_member)ltac:(port_type).
 exists id,source. split;first exact SourceReached. split;first exact Capture.
 by rewrite PFTop PFBottom Sink3 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.

(* Even on a trap, the instruction page-fault signal can arise only
   from the captured frontend bit for this same issue. *)
Theorem instruction_origin choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 43130%num(lane_store(actual choices current)))=false ->
 exists id source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 Store.acc 48372%num source<>[::false].
Proof.
 move=>Init Execution Fault.
 pose view:=actual choices current.
 have Raised:is_zero(Store.acc 43654%num(lane_store view))=false.
 { case Z:(is_zero(Store.acc 43654%num(lane_store view)));last reflexivity.
   have Zero:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 43130%num 43654%num ltac:(member) Z.
   change(is_zero(Store.acc 43130%num(lane_store view))=false)in Fault. rewrite Zero in Fault. discriminate Fault. }
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial _ current records Execution.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)Actual.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.

 case Port:(is_zero(Store.acc 41543%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
 - exfalso. move:Raised. change(is_zero(Store.acc 41543%num(lane_store view))=true)in Port.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43654%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41517%num)(@Eref VarOrder.T 41543%num))ltac:(member).
   have Zero:is_zero(Store.acc 43654%num(lane_store view))=true.
   {
     have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
     rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
     rewrite(CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.field_type view 41517%num(Fuint 1)ltac:(cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.fields List.In];tauto))(CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.field_type view 41543%num(Fuint 1)ltac:(cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.fields List.In];tauto))in Value.
     rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right. exact Port.
   }
   rewrite Zero. discriminate.
 - have[Unit[Valid Flush]]:=CSRActivePortInputs.CSRActivePortInputs.actual_inputs(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Port.
   have[EX _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
   rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in EX.
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current))=>[owner|]in EX;last discriminate EX.
   have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ Origin owner Slot.
   have [id [source [Reached [Captured Payload]]]]:=captured_pf MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)owner issue Init History Slot At.
   exists id,source. split;first exact Reached. split;first exact Captured.
   move=>Zero. rewrite Zero in Payload.
   have PF:is_zero(Store.acc 41517%num(lane_store view))=true by rewrite /view Payload.
   have Off:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
     view 43654%num 41517%num 41543%num ltac:(member) PF.
   rewrite Off in Raised. discriminate Raised.
Qed.

Theorem page_signal choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 43130%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero (Store.acc 43618%num (lane_store (actual choices current)))=true.
Proof.
 move=>Init Domain current records Execution Instr.
 have[_[Load Store]]:=IMCExceptionIdleRun.IMCExceptionIdleRun.actual_idle_fault_zero choices reset_sample initial whole Init Domain current records Execution.
 pose view:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
 have L1055:Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1055 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)Load. reflexivity. }
 have S1053:Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_1053 view)(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)Store. reflexivity. }
 have E1056:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1056%num 1055%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 1056%num Logic.eq_refl).
 have Z1056:Store.acc 1056%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E1056 L1055.
 have E7942:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7942%num 1056%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 7942%num Logic.eq_refl).
 have Z7942:Store.acc 7942%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E7942 Z1056.
 have E41490:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41490%num 7942%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41490%num Logic.eq_refl).
 have Z41490:Store.acc 41490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E41490 Z7942.
 have E43129:=DUTPageFaultSources.DUTPageFaultSources.node_reference view 43129%num 41490%num ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41490%num Logic.eq_refl).
 have Z43129:Store.acc 43129%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E43129 Z41490.
 have E1054:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1054%num 1053%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 1054%num Logic.eq_refl).
 have Z1054:Store.acc 1054%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E1054 S1053.
 have E7941:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7941%num 1054%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 7941%num Logic.eq_refl).
 have Z7941:Store.acc 7941%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E7941 Z1054.
 have E41489:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41489%num 7941%num 1 ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41489%num Logic.eq_refl).
 have Z41489:Store.acc 41489%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E41489 Z7941.
 have E43127:=DUTPageFaultSources.DUTPageFaultSources.node_reference view 43127%num 41489%num ltac:(pfmember)(DUTPageFaultSources.DUTPageFaultSources.field_type view 41489%num Logic.eq_refl).
 have Z43127:Store.acc 43127%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite E43127 Z41489.
 have TL:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 43129%num Logic.eq_refl.
 have TS:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1 DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 43127%num Logic.eq_refl.
 have[TB _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43654%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41517%num)(@Eref VarOrder.T 41543%num))ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in TB. rewrite(CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.field_type view 41517%num(Fuint 1)ltac:(cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.fields List.In];tauto))(CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.field_type view 41543%num(Fuint 1)ltac:(cbn[CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.fields List.In];tauto))in TB.
 have[TI _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43130%num(@Eref VarOrder.T 43654%num)ltac:(member).
 cbn[LoFirrtl.type_of_fexpr]in TI. rewrite TB in TI.
 have NodeL:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43653%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43130%num)(@Eref VarOrder.T 43129%num))ltac:(member).
 have TBoth:=proj1 NodeL. cbn[LoFirrtl.type_of_fexpr]in TBoth. rewrite TI TL in TBoth.
 have ZL:=CSRNoExceptionWriterCauses.CSRNoExceptionWriterCauses.bor_zero view 43653%num 43130%num 43129%num TI TL Instr ltac:(rewrite Z43129;reflexivity)NodeL.
 have PFZero:=CSRNoExceptionWriterCauses.CSRNoExceptionWriterCauses.bor_zero view 43618%num 43653%num 43127%num TBoth TS ZL ltac:(rewrite Z43127;reflexivity)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43618%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43653%num)(@Eref VarOrder.T 43127%num))ltac:(member)).
 exact PFZero.
Qed.
Theorem actual_no_page choices inputs initial current records :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 43130%num(lane_store(actual choices current)))=true /\
 is_zero(Store.acc 43618%num(lane_store(actual choices current)))=true.
Proof.
 move=> Init Domain Execution.
 have Clear:is_zero(Store.acc 43130%num(lane_store(actual choices current)))=true.
 { case Raised:(is_zero(Store.acc 43130%num(lane_store(actual choices current))));first reflexivity.
   have[id[source[Reached[_ Nonzero]]]]:=instruction_origin choices inputs initial current records Init Execution Raised.
   exfalso. apply Nonzero.
   exact (IMCExceptionIFaultRun.IMCExceptionIFaultRun.reached_zero choices _ initial _ id source Init Reached). }
 split;first exact Clear.
 exact (page_signal choices _ initial _ Init Domain current records Execution Clear).
Qed.
End IMCExceptionPageGate.
