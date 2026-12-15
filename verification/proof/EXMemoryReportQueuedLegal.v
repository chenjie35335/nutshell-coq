From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportJointExecution EXMemoryReportJointWitness DUTMemoryRequestDescriptor DUTMemoryReachedView DUTMemoryCapturedClassWidth ReferenceMemoryWidthFromMask DUTLSULegalInputRun DUTMemoryReportRequestOwner EXTokenHistoryValidity DUTLSURequestOwner EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw.
From NutProof Require EXMemoryReportLegalCapture EXMemoryReportQueueExecution.
Module EXMemoryReportQueuedLegal.
Theorem witnessed_capture_legal_payload choices inputs initial prefix future stores e :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=prefix++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores e ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial prefix(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e) ->
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores e.
Proof.
 intros Whole Initialize Along Witness Reached.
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
 DUTMemoryReachedView.DUTMemoryReachedView.reached_actual_view choices initial prefix(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e)Reached.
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
Theorem execute_legal_queue_labels q choices inputs initial sample samples future final :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists k tokens stores entry labels,
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k final tokens stores entry labels /\
 (forall e,List.In(Some e)labels ->EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores e).
Proof.
 intros Whole Initialize Along Run.
 have [k [tokens [stores [entry [labels [History [Issues [Captures Labels]]]]]]]]:=
 EXMemoryReportQueueExecution.EXMemoryReportQueueExecution.execute_nonempty q choices _ initial sample samples final Initialize Run.
 exists k,tokens,stores,entry,labels. split;first exact History.
 move=> e Member.
 have [_ Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member q choices k final tokens stores entry labels e History Member.
 have Pointwise:=proj1(List.Forall_forall (EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(sample::samples))labels)Labels.
 have Reached:=Pointwise(Some e)Member e erefl.
 exact(witnessed_capture_legal_payload choices inputs initial(sample::samples)future stores e Whole Initialize Along Witness Reached).
Qed.
Print Assumptions witnessed_capture_legal_payload.
Print Assumptions execute_legal_queue_labels.
Theorem execute_accepted_legal_payload q choices inputs initial sample samples future final p0 p1 older i0 previous i1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 final) :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists k tokens stores e,
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k final tokens stores(Some e) /\
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores e /\
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload
 (MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e).
Proof.
 move=> Whole Initialize Along Run Enabled.
 have [k [tokens [stores [entry [History Legal]]]]]:=
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.execute_legal_captures
 choices inputs initial sample samples future final Whole Initialize Along Run.
 have [e [At Width]]:=EXMemoryReportAcceptedOrigin.EXMemoryReportAcceptedOrigin.accepted_labelled_payload q choices k p0 p1 older i0 previous i1 final tokens stores entry before after History Enabled.
 exists k,tokens,stores,e. split;first by rewrite -At.
 split;[exact(Legal e At)|exact Width].
Qed.
Print Assumptions execute_accepted_legal_payload.
End EXMemoryReportQueuedLegal.
