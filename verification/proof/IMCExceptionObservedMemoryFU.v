From NutProof Require IMCExceptionFaultOwnerValid.
From NutProof Require IMCExceptionDecodedIRQ.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryWidthCaptureFaultLocal DUTExceptionPayloadFaultInverse EXOwnerUnflushedInstrValid FrontendIMCLegalInstructionDomain CSRExceptionEXHistory CSRExceptionPayloadPortsBindings EXFunctionFUHistory DUTDecoderSourceFault DUTDecoderSourceFaultBindings DUTInstructionAccessFault ParameterizedRFTransitionCone EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner.
Module IMCExceptionObservedMemoryFU.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Ltac port_member:=apply CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.pending;cbn[CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.statements List.In];tauto.
Ltac port_type:=apply CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.field_type;cbn[CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.typed_fields List.In];tauto.
(* Only the actual surviving EX owner is used. Speculative/cancelled ordinary
   captures elsewhere remain unrestricted by this theorem. *)
Theorem current_ex_memory_fu q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 move=>Init Domain History Slot At Ordinary Reset Flush Trap.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.


 have InstrValid:=EXOwnerUnflushedInstrValid.EXOwnerUnflushedInstrValid.actual_instr_valid choices k states tokens stores previous edge_inputs view owner Origin Slot Flush.
 have [_ [_ [Signal _]]]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control view.
 have ExcClear:is_zero(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Signal InstrValid in Trap.
   case E:(is_zero(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite E in Trap. discriminate Trap. }
 have[PFPort AccessPort]:=DUTExceptionPayloadFaultInverse.DUTExceptionPayloadFaultInverse.frontend_fault_ports_clear view ExcClear.
 have Local:=MemoryWidthCaptureFaultLocal.MemoryWidthCaptureFaultLocal.recorded_source q choices inputs initial k states tokens stores entry labels cache query output owner issue Init History At Ordinary.
 destruct Local as[id[source[SourceReached[Capture[Memory[Word[FU[Fault3[Fault14 ClearFU]]]]]]]]].
 have Sink3:=CSRExceptionEXHistory.CSRExceptionEXHistory.same_issue_history_payload choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)3(erefl true)owner Slot.
 rewrite At in Sink3. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Sink3.
 rewrite Fault3 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Sink3.
 have Sink14:=CSRExceptionEXHistory.CSRExceptionEXHistory.same_issue_history_payload choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)14(erefl true)owner Slot.
 rewrite At in Sink14. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Sink14.
 rewrite Fault14 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Sink14.
 have PFTop:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41517%num 7990%num 1 ltac:(port_member)ltac:(port_type).
 have PFBottom:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7990%num 7642%num 1 ltac:(port_member)ltac:(port_type).
 have AccessTop:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41530%num 8001%num 1 ltac:(port_member)ltac:(port_type).
 have AccessBottom:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8001%num 7664%num 1 ltac:(port_member)ltac:(port_type).
 have PFTransport:Store.acc 41517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num source).
 { by rewrite PFTop PFBottom Sink3 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have AccessTransport:Store.acc 41530%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48497%num source).
 { by rewrite AccessTop AccessBottom Sink14 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have PFType:=DUTDecoderSourceFault.DUTDecoderSourceFault.field_type capture 48372%num(Fuint 1)ltac:(cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.fields List.In];tauto).
 have PFAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection capture 48372%num 46465%num 1
 ltac:(apply DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_pending;cbn[DUTDecoderSourceFaultBindings.DUTDecoderSourceFaultBindings.control_equation_statements List.In];tauto)PFType.
 have FitPF:LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num source)=Store.acc 48372%num source.
 { rewrite SameSource PFAlias. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _). }
 have AccessEquation:=DUTInstructionAccessFault.DUTInstructionAccessFault.access_fault_characterization capture.
 have AccessWidth:size(Store.acc 48497%num source)= 1 by rewrite SameSource AccessEquation;reflexivity.
 have FitAccess:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1(Store.acc 48497%num source)AccessWidth.
 rewrite PFTransport FitPF in PFPort.
 rewrite AccessTransport FitAccess in AccessPort.
 have IRQ:=IMCExceptionDecodedIRQ.IMCExceptionDecodedIRQ.reached_decoder_irq_zero choices inputs initial id source Init Domain SourceReached.
 have IRQClear:is_zero(Store.acc 48349%num source)=true by rewrite IRQ zeros_is_zero.
 rewrite -SameSource in AccessEquation. rewrite AccessEquation in AccessPort.
 have AccessClear:
 is_zero(extract 38 32(Store.acc 48389%num source))=true \/is_zero(Store.acc 48350%num source)=false.
 { case PC:(is_zero(extract 38 32(Store.acc 48389%num source)))in AccessPort|-*;first by left.
   right. case VM:(is_zero(Store.acc 48350%num source))in AccessPort|-*;first discriminate AccessPort. reflexivity. }
 have Decode:MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear source:=conj IRQClear(conj PFPort AccessClear).
 have IssueFU:=ClearFU Decode.
 have Current:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in Current. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current.
 rewrite Current IssueFU. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat 3 1).
Qed.
Print Assumptions current_ex_memory_fu.
End IMCExceptionObservedMemoryFU.
