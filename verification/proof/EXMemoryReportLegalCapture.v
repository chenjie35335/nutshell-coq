From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportJointExecution EXMemoryReportJointWitness DUTMemoryRequestDescriptor DUTMemoryReachedView DUTMemoryCapturedClassWidth ReferenceMemoryWidthFromMask DUTLSULegalInputRun DUTMemoryReportRequestOwner EXTokenHistoryValidity DUTLSURequestOwner EXFunctionPacketOrigin EXFunctionJointHistory EXFunctionHistoryRaw.
Module EXMemoryReportLegalCapture.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module X:=EXMemoryReportJointExecution.EXMemoryReportJointExecution.
Module W:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Module D:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Module B:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module M:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module S:=LoRunPrefixSamples.LoRunPrefixSamples.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition legal_payload(stores:nat->option Store.t)(e:J.capture):Prop :=
 exists id issue descriptor,
 J.capture_token e=Some id /\ stores id=Some issue /\ List.In descriptor D.selectors /\
 C.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(D.function_tag descriptor) /\
 andB(low 32(Store.acc 8378%num issue))(M.dut_mask descriptor)=M.dut_literal descriptor /\
 O.captured_width(J.capture_write e)(J.capture_store e)=from_nat 7(B.selected_width descriptor).
Theorem retained_capture_legal_payload choices inputs initial prefix future k final tokens stores entry :
 S.samples inputs=prefix++future ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(C.zero_sample lo_module_0_ports)(S.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 J.history choices k final tokens stores entry ->
 X.captures_reached choices initial prefix entry ->
 forall e,entry=Some e ->legal_payload stores e.
Proof.
 intros Whole Initialize Along History Reached e At.
 have Witness:=W.same_history_capture_witness choices k final tokens stores entry History e At.
 destruct Witness as [older Witness]. destruct Witness as [source_inputs Witness].
 destruct Witness as [source_states Witness]. destruct Witness as [source_tokens Witness].
 destruct Witness as [origin Witness]. destruct Witness as [source_view Witness].
 destruct Witness as [SourceHistory [SameSource [SameToken [Maps Gate]]]].
 have Capture:(negb(is_zero(Store.acc 1835%num(J.capture_store e))) || negb(is_zero(Store.acc 1852%num(J.capture_store e))))=true.
 { destruct Gate as [Normal [[Kind Read]|[Kind [Read Write]]]].
   - by rewrite Read.
   - by rewrite Read Write. }
 rewrite SameSource in Capture.
 have Request:=DUTMemoryReportRequestOwner.DUTMemoryReportRequestOwner.capture_has_request source_view Capture.
 have [sample [rest [suffix [reached_states [phase [previous [edge_inputs [view [Parts [Run SameReached]]]]]]]]]]:=
 DUTMemoryReachedView.DUTMemoryReachedView.reached_actual_view choices initial prefix(J.capture_cycle e)(J.capture_store e)(Reached e At).
 have SourceWhole:S.samples inputs=(sample::rest)++(suffix++future).
 { rewrite Whole Parts catA. reflexivity. }
 have ReachedRequest:is_zero(Store.acc 105%num(L.lane_store view))=false.
 { rewrite -SameReached SameSource. exact Request. }
 have [idle_state [IdleRoot Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial sample rest (suffix++future) reached_states SourceWhole Initialize Along Run.
 have Equal:idle_state=V.view_state view.
 { rewrite (V.view_root view) in IdleRoot. inversion IdleRoot;reflexivity. }
 subst idle_state.
 have SourceIdle:Store.acc 44938%num(L.lane_store source_view)=[::false;false;false].
 { rewrite -SameSource SameReached. exact Idle. }
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(J.capture_cycle e)source_states source_tokens
 (W.source_tokens choices(J.capture_cycle e)source_states source_tokens origin SourceHistory)(V.view_state source_view)(V.view_root source_view).
 have [id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner source_view source_tokens Valid SourceIdle Request.
 have Bound:=W.source_ex_bound choices(J.capture_cycle e)source_states source_tokens origin id SourceHistory Slot.
 have [issue IssueAt]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices(J.capture_cycle e)source_states source_tokens origin SourceHistory id Slot.
 have CurrentAt:stores id=Some issue by rewrite (Maps id Bound) IssueAt.
 have [descriptor [Member [Function Match]]]:=DUTMemoryRequestDescriptor.DUTMemoryRequestDescriptor.prefix_request_descriptor choices inputs initial sample rest (suffix++future) reached_states(F.Cycle phase) previous edge_inputs view SourceWhole Initialize Along Run ReachedRequest.
 have Width:=DUTMemoryCapturedClassWidth.DUTMemoryCapturedClassWidth.idle_captured_class_width view(J.capture_write e)descriptor Member Idle Function.
 have [words [Words Projection]]:=H.history_instruction_projection choices(J.capture_cycle e)source_states source_tokens origin SourceHistory.
 have [Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices(J.capture_cycle e)source_states source_tokens words Words (V.view_state source_view)(V.view_root source_view).
 have Instruction:=Instructions id Slot.
 rewrite (Projection id) IssueAt in Instruction. cbn[H.field_value] in Instruction.
 have [_ Observed]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices(J.capture_cycle e)source_states source_tokens origin SourceHistory (V.view_state source_view)(V.view_root source_view)id Slot.
 rewrite IssueAt in Observed. cbn[H.field_value] in Observed.
 rewrite -SameReached SameSource Instruction DUTMemoryRequestDescriptor.DUTMemoryRequestDescriptor.low32_fit64 in Match.
 rewrite -SameReached SameSource Observed in Function.
 exists id,issue,descriptor. split;first by rewrite SameToken Slot.
 split;first exact CurrentAt. split;first exact Member. split;first exact Function.
 split;first exact Match. by rewrite SameReached.
Qed.
Theorem execute_legal_captures choices inputs initial sample samples future final :
 S.samples inputs=(sample::samples)++future ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(C.zero_sample lo_module_0_ports)(S.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 R.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists k tokens stores entry,J.history choices k final tokens stores entry /\
 (forall e,entry=Some e ->legal_payload stores e).
Proof.
 intros Whole Initialize Along Run.
 have [k [tokens [stores [entry [History [Issues Reached]]]]]]:=X.execute_nonempty choices _ initial sample samples final Initialize Run.
 exists k,tokens,stores,entry. split;first exact History.
 exact(retained_capture_legal_payload choices inputs initial(sample::samples)future k final tokens stores entry Whole Initialize Along History Reached).
Qed.
Print Assumptions retained_capture_legal_payload.
Print Assumptions execute_legal_captures.
End EXMemoryReportLegalCapture.
