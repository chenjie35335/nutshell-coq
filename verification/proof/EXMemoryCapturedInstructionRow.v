From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCapturedInstructionKind DUTMemoryInstructionRows DUTMemoryLegalRequestOrigin EXMemoryRetainedOrigin DUTMemoryFunctionSelectedKindRequest
 EXFunctionFUInputOrigin EXFunctionJointHistory DUTQueueNoSecondCapture DUTRawRegisterIndex DUTLSUInputFUClass DUTLSURequestProperties.
Module EXMemoryCapturedInstructionRow.
(* An independent legal-prefix witness is used only for the physical instruction
   scalar below. Its origin map is discarded and never aligned with the caller. *)
Lemma reached_request_non_atomic choices inputs initial id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 is_zero(Store.acc 105%num source)=false ->low 7(Store.acc 7678%num source)<>from_nat 7 47.
Proof.
 move=> Initialize Along Reached Request.
 destruct(DUTMemoryReachedView.DUTMemoryReachedView.reached_actual_view choices initial _ id source Reached)
 as[sample[rest[suffix[final[phase[previous[edge_inputs[view[Parts[Run Same]]]]]]]]]].
 have Active:is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite -Same. exact Request. }
 have[last[tokens[stores[owner[enqueue[packet[History[Slot[Earlier[Event[Legal Other]]]]]]]]]]]:=DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.prefix_request_origin choices inputs initial sample rest suffix final(LoFormalExpr.LoFormalExpr.Cycle phase)previous edge_inputs view Parts Initialize Along Run Active.
 rewrite Same. exact(DUTLSULegalInputRun.DUTLSULegalInputRun.legal_instruction_non_atomic choices _ Legal).
Qed.
Theorem same_trace_capture_row q choices inputs initial k states tokens stores entry labels cache query output e owner issue :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 entry=Some e ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some owner ->stores owner=Some issue ->
 exists d,List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind d.
Proof.
 intros Initialize Along H At Slot Recorded.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ H e At.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound choices stores e owner Witness Slot.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ H e At.
 have IdleSource:=EXMemoryCapturedInstructionKind.EXMemoryCapturedInstructionKind.reached_outer_idle choices inputs initial _ _ Initialize Along Reached.
 destruct Witness as[older[edge_inputs[past[ptokens[origin[view[Origin[Same[Token[Maps Gate]]]]]]]]]].
 have Idle:Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false].
 { rewrite -Same. exact IdleSource. }
 have EX:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some owner.
 { rewrite -Token. exact Slot. }
 have SourceRecorded:origin owner=Some issue.
 { rewrite -(Maps owner Bound). exact Recorded. }
 have[words[WordHistory Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection _ _ _ _ _ Origin.
 have[Instructions Rest]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence _ _ _ _ _ WordHistory _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner EX.
 rewrite(Projection owner)SourceRecorded in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 have Capture:(~~is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view))||
 ~~is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true.
 { rewrite -Same. destruct Gate as[Reset [[Kind Read]|[Kind[Read Write]]]].
   - by rewrite Read.
   - by rewrite Write orbT. }
 have Request:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request view Capture.
 have RequestSource:is_zero(Store.acc 105%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e))=false.
 { rewrite Same. exact Request. }
 have DifferentCapture:=reached_request_non_atomic choices inputs initial _ _ Initialize Along Reached RequestSource.
 rewrite Same in DifferentCapture.
 have Input:=DUTLSURequestProperties.DUTLSURequestProperties.idle_request_input view Idle Request.
 have InputActive:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Input.
 have FU:=DUTLSUInputFUClass.DUTLSUInputFUClass.input_active_fu_one choices _ _ _ _ view InputActive.
 destruct(EXFunctionFUInputOrigin.EXFunctionFUInputOrigin.actual_ex_input_origin _ _ _ _ _ Origin _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner EX)
 as[enqueue[second[source[Earlier[Event[Word[Raw[Function InputFU]]]]]]]].
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Event. subst second.
 destruct Event as[source_previous[source_inputs[source_states[source_origins[source_view[SourceHistory[SourceSame SourceCapture]]]]]]].
 rewrite SourceSame in Word Function InputFU.
 have SourceWord:low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=low 32(Store.acc 8378%num issue).
 { have Equal:=f_equal(low 32)(Logic.eq_trans(Logic.eq_sym Word)Instruction).
   rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view)
   !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent
   !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
   !(low_low _ (erefl true:32<=64))in Equal. exact Equal. }
 have Different:low 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))<>from_nat 7 47.
 { rewrite Word EXLSUNonAtomicFunction.EXLSUNonAtomicFunction.low7_fit64
 (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view)
 EXLSUNonAtomicFunction.EXLSUNonAtomicFunction.low7_fit64 in DifferentCapture. exact DifferentCapture. }
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=from_nat 3 1.
 { rewrite -InputFU. exact FU. }
 have[d[DM[Selected[Value Pattern]]]]:=DUTMemoryInstructionRows.DUTMemoryInstructionRows.input_selected_instruction source_view Different SourceFU.
 have IssuePattern:andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
 { change(andB(low 32(Store.acc 8378%num issue))(zext(32-DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width d)(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits d))=zext(32-DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width d)(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits d)).
   rewrite -SourceWord. exact Pattern. }
 have Kind:=DUTMemoryFunctionSelectedKindRequest.DUTMemoryFunctionSelectedKindRequest.capture_gate_kind view e Same Gate Idle.
 change(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=
 nth false(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))3)in Kind.
 rewrite Function ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent Value in Kind.
 exists d. split;first exact DM. split;first exact IssuePattern. exact Kind.
Qed.
Print Assumptions same_trace_capture_row.
End EXMemoryCapturedInstructionRow.
