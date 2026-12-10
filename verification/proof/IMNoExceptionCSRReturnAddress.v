From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionRecordedOperandClear DUTIMNormalFU3SystemInstruction DUTEcallCaptureValues DUTBreakCaptureValues FrontendIMOwnerExecution EXSupportedMemoryIssueHistory CSRSelectedImmediateHistory.
From NutProof Require MInstructionCaptureFUCause EXFunctionFUHistory.
Module IMNoExceptionCSRReturnAddress.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module H:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Section Actual.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)
 (choices:F.invalid_choices)(inputs:seq(VarOrder.T*seq bits))(initial:C.circuit_state)
 (k:nat)(states:C.circuit_state)(tokens:T.tokens)(stores:nat->option Store.t)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)
 (labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture))
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture)
 (previous:C.circuit_state)(edge_inputs:seq(VarOrder.T*bits))
 (view:V.edge_view choices(F.Cycle k)previous edge_inputs states)(owner:nat)(issue:Store.t).
Hypothesis Init:R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Hypothesis History:H.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output.
Hypothesis Slot:T.ex_token tokens=Some owner.
Hypothesis At:stores owner=Some issue.
Hypothesis Reset:is_zero(Store.acc 1297%num(A.lane_store view))=true.
Hypothesis Flush:is_zero(Store.acc 7951%num(A.lane_store view))=true.
Lemma ex_fu_from_record:
 Store.acc 7967%num(A.lane_store view)=C.fit(Fuint 3)(Store.acc 8337%num issue).
Proof.
 have Pipeline:=H.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Current:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores Origin(V.view_state view)(V.view_root view)owner Slot.
 rewrite At in Current. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current. exact Current.
Qed.
Theorem actual_fu3_address:
 Store.acc 7967%num(A.lane_store view)=from_nat 3 3 ->
 Store.acc 43683%num(A.lane_store view)=from_N 12 0 \/Store.acc 43683%num(A.lane_store view)=from_N 12 1.
Proof.
 move=>Unit.
 have Pipeline:=H.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Sources:EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)stores.
 { move=>id source Seen. exact(proj1(EXSupportedMemoryIssueHistory.EXSupportedMemoryIssueHistory.same_trace_recorded_sources _ _ _ _ _ _ _ _ _ _ _ _ _ History id source Seen)). }
 have Recorded:=FrontendIMOwnerExecution.FrontendIMOwnerExecution.recorded_from_frontend choices _ initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores Init(D.im_domain choices initial _ Domain)Origin Sources.
 have IssueIM:=Recorded owner issue At.
 have[id[source[Reached[Capture[Word[FU[FrontendClear[Kind Immediate]]]]]]]]:=IMNoExceptionRecordedOperandClear.IMNoExceptionRecordedOperandClear.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init Domain History Slot At Reset Flush.
 rewrite Word FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64 in IssueIM.
 have CurrentFU:=ex_fu_from_record. rewrite FU P.fit_idempotent in CurrentFU.
 have InputFU:C.fit(Fuint 3)(Store.acc 3347%num source)=from_nat 3 3 by rewrite -CurrentFU Unit.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have CIM:FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(A.lane_store capture))by rewrite -SameSource.
 have CFront:MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(A.lane_store capture)by rewrite -SameSource.
 have CFU:C.fit(Fuint 3)(Store.acc 3347%num(A.lane_store capture))=from_nat 3 3 by rewrite -SameSource.
 have Instruction:=DUTIMNormalFU3SystemInstruction.DUTIMNormalFU3SystemInstruction.actual_source_system capture CIM CFront CFU.
 have Captured:Store.acc 3348%num source=[::true] /\(Store.acc 3333%num source=zeros 64 \/Store.acc 3333%num source=from_N 64 1).
 { destruct Instruction as[Call|Break].
   - have[_[CK CI]]:=DUTEcallCaptureValues.DUTEcallCaptureValues.actual_capture0 capture Call.
     split;first by rewrite SameSource CK. left. rewrite SameSource CI.
     case:(~~is_zero(Store.acc 49964%num(A.lane_store capture))||~~is_zero(Store.acc 48372%num(A.lane_store capture))||~~is_zero(Store.acc 48497%num(A.lane_store capture)));reflexivity.
   - have[_[CK CI]]:=DUTBreakCaptureValues.DUTBreakCaptureValues.actual_capture0 capture Break.
     split;first by rewrite SameSource CK. rewrite SameSource CI.
     case:(~~is_zero(Store.acc 49964%num(A.lane_store capture))||~~is_zero(Store.acc 48372%num(A.lane_store capture))||~~is_zero(Store.acc 48497%num(A.lane_store capture)));[left|right];reflexivity. }
 destruct Captured as[CapturedKind CapturedWord].
 have IssueKind:Store.acc 8102%num issue=[::true]by rewrite Kind CapturedKind.
 have Address:=CSRSelectedImmediateHistory.CSRSelectedImmediateHistory.same_owner_immediate choices k states tokens stores previous edge_inputs view owner issue Origin Slot At IssueKind.
 rewrite Immediate in Address.
 destruct CapturedWord as[Zero|One].
 - left. rewrite Zero in Address. exact Address.
 - right. rewrite One in Address. exact Address.
Qed.
End Actual.
End IMNoExceptionCSRReturnAddress.
Print Assumptions IMNoExceptionCSRReturnAddress.actual_fu3_address.
