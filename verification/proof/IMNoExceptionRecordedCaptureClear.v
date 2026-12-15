From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMRecordedCaptureLocal MInstructionCaptureFUCause MemoryWidthCaptureFaultLocal DUTExceptionPayloadFaultInverse EXOwnerUnflushedInstrValid IMNoExceptionMemoryDecodeIRQ IMNoExceptionExecutionDomain CSRExceptionEXHistory CSRExceptionPayloadPortsBindings EXFunctionFUHistory DUTDecoderSourceFault DUTDecoderSourceFaultBindings DUTInstructionAccessFault ParameterizedRFTransitionCone EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner.
Module IMNoExceptionRecordedCaptureClear.











Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Ltac port_member:=apply NutProof.CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.pending;cbn[NutProof.CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.statements List.In];tauto.
Ltac port_type:=apply NutProof.CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type;cbn[NutProof.CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields List.In];tauto.
(* Only the actual surviving EX owner is used. Speculative/cancelled ordinary
   captures elsewhere remain unrestricted by this theorem. *)
Theorem current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)owner issue:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists id source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 Store.acc 8337%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source) /\
 MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source.
Proof.
 move=>Init Domain History Slot At Reset Flush.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have NoException:=NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reached_dut_clear choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Domain Reached.
 have InstrValid:=EXOwnerUnflushedInstrValid.EXOwnerUnflushedInstrValid.actual_instr_valid choices k states tokens stores previous edge_inputs view owner Origin Slot Flush.
 have ExcClear:=NoException Reset InstrValid.
 have[PFPort AccessPort]:=DUTExceptionPayloadFaultInverse.DUTExceptionPayloadFaultInverse.frontend_fault_ports_clear view ExcClear.
 have Local:=IMRecordedCaptureLocal.IMRecordedCaptureLocal.recorded_source q choices inputs initial k states tokens stores entry labels cache query output owner issue Init History At.
 destruct Local as[id[source[SourceReached[Capture[Word[FU[Fault3 Fault14]]]]]]].
 have Sink3:=NutProof.CSRExceptionEXHistory.CSRExceptionEXHistory.same_issue_history_payload choices k states tokens stores Origin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)3(erefl true)owner Slot.
 rewrite At in Sink3. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Sink3.
 rewrite Fault3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Sink3.
 have Sink14:=NutProof.CSRExceptionEXHistory.CSRExceptionEXHistory.same_issue_history_payload choices k states tokens stores Origin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)14(erefl true)owner Slot.
 rewrite At in Sink14. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Sink14.
 rewrite Fault14 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Sink14.
 have PFTop:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41517%num 7990%num 1 ltac:(port_member)ltac:(port_type).
 have PFBottom:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7990%num 7642%num 1 ltac:(port_member)ltac:(port_type).
 have AccessTop:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41530%num 8001%num 1 ltac:(port_member)ltac:(port_type).
 have AccessBottom:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8001%num 7664%num 1 ltac:(port_member)ltac:(port_type).
 have PFTransport:Store.acc 41517%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num source).
 { by rewrite PFTop PFBottom Sink3 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have AccessTransport:Store.acc 41530%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48497%num source).
 { by rewrite AccessTop AccessBottom Sink14 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have Saved:=Capture.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have PFType:=DUTDecoderSourceFault.DUTDecoderSourceFault.field_type capture 48372%num(Fuint 1)ltac:(cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.fields List.In];tauto).
 have PFAlias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection capture 48372%num 46465%num 1
 ltac:(apply DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_pending;cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_statements List.In];tauto)PFType.
 have FitPF:firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num source)=Store.acc 48372%num source.
 { rewrite SameSource PFAlias. exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _). }
 have AccessEquation:=DUTInstructionAccessFault.DUTInstructionAccessFault.access_fault_characterization capture.
 have AccessWidth:size(Store.acc 48497%num source)= 1 by rewrite SameSource AccessEquation;reflexivity.
 have FitAccess:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1(Store.acc 48497%num source)AccessWidth.
 rewrite PFTransport FitPF in PFPort.
 rewrite AccessTransport FitAccess in AccessPort.
 have IRQ:=IMNoExceptionMemoryDecodeIRQ.IMNoExceptionMemoryDecodeIRQ.reached_decoder_irq_zero choices inputs initial id source Init Domain SourceReached.
 have IRQClear:is_zero(Store.acc 48349%num source)=true by rewrite IRQ zeros_is_zero.
 exists id,source. split;first exact SourceReached. split;first exact Saved.
 split;first exact Word. split;first exact FU.
 exact(conj IRQClear(conj PFPort AccessPort)).
Qed.
End IMNoExceptionRecordedCaptureClear.
Print Assumptions IMNoExceptionRecordedCaptureClear.current_ex_capture_clear.
