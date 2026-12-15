From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportJointExecution EXMemoryReportJointWitness DUTMemoryRequestDescriptor DUTMemoryReachedView DUTMemoryCapturedClassWidth ReferenceMemoryWidthFromMask DUTLSULegalInputRun DUTMemoryReportRequestOwner EXTokenHistoryValidity DUTLSURequestOwner EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw.
Module EXMemoryReportLegalCapture.















Definition legal_payload(stores:nat->option Store.t)(e:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):Prop :=
 exists id issue descriptor,
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\ List.In descriptor DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag descriptor) /\
 andB(low 32(Store.acc 8378%num issue))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal descriptor /\
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)=from_nat 7(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor).
Theorem retained_capture_legal_payload choices inputs initial prefix future k final tokens stores entry :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=prefix++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k final tokens stores entry ->
 EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial prefix entry ->
 forall e,entry=Some e ->legal_payload stores e.
Proof.
 intros Whole Initialize Along History Reached e At.
 have Witness:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness choices k final tokens stores entry History e At.
 destruct Witness as [older Witness]. destruct Witness as [source_inputs Witness].
 destruct Witness as [source_states Witness]. destruct Witness as [source_tokens Witness].
 destruct Witness as [origin Witness]. destruct Witness as [source_view Witness].
 destruct Witness as [SourceHistory [SameSource [SameToken [Maps Gate]]]].
 have Capture:(negb(is_zero(Store.acc 1835%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e))) || negb(is_zero(Store.acc 1852%num(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e))))=true.
 { destruct Gate as [Normal [[Kind Read]|[Kind [Read Write]]]].
   - by rewrite Read.
   - by rewrite Read Write. }
 rewrite SameSource in Capture.
 have Request:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request source_view Capture.
 have [sample [rest [suffix [reached_states [phase [previous [edge_inputs [view [Parts [Run SameReached]]]]]]]]]]:=
 DUTMemoryReachedView.DUTMemoryReachedView.reached_actual_view choices initial prefix(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)(Reached e At).
 have SourceWhole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::rest)++(suffix++future).
 { rewrite Whole Parts catA. reflexivity. }
 have ReachedRequest:is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite -SameReached SameSource. exact Request. }
 have [idle_state [IdleRoot Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial sample rest (suffix++future) reached_states SourceWhole Initialize Along Run.
 have Equal:idle_state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in IdleRoot. inversion IdleRoot;reflexivity. }
 subst idle_state.
 have SourceIdle:Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)=[::false;false;false].
 { rewrite -SameSource SameReached. exact Idle. }
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)source_states source_tokens
 (EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)source_states source_tokens origin SourceHistory)(ActualFlatEdgeView.ActualFlatEdgeView.view_state source_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root source_view).
 have [id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner source_view source_tokens Valid SourceIdle Request.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)source_states source_tokens origin id SourceHistory Slot.
 have [issue IssueAt]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)source_states source_tokens origin SourceHistory id Slot.
 have CurrentAt:stores id=Some issue by rewrite (Maps id Bound) IssueAt.
 have [descriptor [Member [Function Match]]]:=DUTMemoryRequestDescriptor.DUTMemoryRequestDescriptor.prefix_request_descriptor choices inputs initial sample rest (suffix++future) reached_states(LoFormalExpr.LoFormalExpr.Cycle phase) previous edge_inputs view SourceWhole Initialize Along Run ReachedRequest.
 have Width:=DUTMemoryCapturedClassWidth.DUTMemoryCapturedClassWidth.idle_captured_class_width view(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)descriptor Member Idle Function.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)source_states source_tokens origin SourceHistory.
 have [Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)source_states source_tokens words Words (ActualFlatEdgeView.ActualFlatEdgeView.view_state source_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root source_view).
 have Instruction:=Instructions id Slot.
 rewrite (Projection id) IssueAt in Instruction. cbn[EXFunctionHistory.EXFunctionHistory.field_value] in Instruction.
 have [_ Observed]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)source_states source_tokens origin SourceHistory (ActualFlatEdgeView.ActualFlatEdgeView.view_state source_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root source_view)id Slot.
 rewrite IssueAt in Observed. cbn[EXFunctionHistory.EXFunctionHistory.field_value] in Observed.
 rewrite -SameReached SameSource Instruction DUTMemoryRequestDescriptor.DUTMemoryRequestDescriptor.low32_fit64 in Match.
 rewrite -SameReached SameSource Observed in Function.
 exists id,issue,descriptor. split;first by rewrite SameToken Slot.
 split;first exact CurrentAt. split;first exact Member. split;first exact Function.
 split;first exact Match. by rewrite SameReached.
Qed.
Theorem execute_legal_captures choices inputs initial sample samples future final :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists k tokens stores entry,EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k final tokens stores entry /\
 (forall e,entry=Some e ->legal_payload stores e).
Proof.
 intros Whole Initialize Along Run.
 have [k [tokens [stores [entry [History [Issues Reached]]]]]]:=EXMemoryReportJointExecution.EXMemoryReportJointExecution.execute_nonempty choices _ initial sample samples final Initialize Run.
 exists k,tokens,stores,entry. split;first exact History.
 exact(retained_capture_legal_payload choices inputs initial(sample::samples)future k final tokens stores entry Whole Initialize Along History Reached).
Qed.
Print Assumptions retained_capture_legal_payload.
Print Assumptions execute_legal_captures.
End EXMemoryReportLegalCapture.
