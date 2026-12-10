From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionRecordedCaptureClear MInstructionSourceFields MInstructionCaptureFUCause WordAddCaptureCausality EXFunctionFUHistory.
Module IMNoExceptionArithmeticFU.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module H:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Clear:=IMNoExceptionRecordedCaptureClear.IMNoExceptionRecordedCaptureClear.
Module M:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module W:=WordAddCaptureCausality.WordAddCaptureCausality.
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
Theorem m_normal_fu op:M.pattern op(Store.acc 8378%num issue) ->Store.acc 7967%num(A.lane_store view)=from_nat 3 2.
Proof.
 move=>Pattern.
 have[id[source[Reached[Capture[Word[FU FrontendClear]]]]]]:=Clear.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init Domain History Slot At Reset Flush.
 rewrite Word in Pattern. apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have CP:M.pattern op(Store.acc 3388%num(A.lane_store capture))by rewrite -SameSource.
 have CF:MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(A.lane_store capture)by rewrite -SameSource.
 have InputFU:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_input_fu_two_iff capture op CP)CF.
 rewrite ex_fu_from_record FU SameSource InputFU. apply P.fit_at_width. exact(size_from_nat 3 2).
Qed.
Theorem word_add_normal_fu op:W.pattern op(Store.acc 8378%num issue) ->Store.acc 7967%num(A.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern.
 have[id[source[Reached[Capture[Word[FU FrontendClear]]]]]]:=Clear.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init Domain History Slot At Reset Flush.
 rewrite Word in Pattern. apply(proj1(W.pattern_fit op _))in Pattern.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have CP:W.pattern op(Store.acc 3388%num(A.lane_store capture))by rewrite -SameSource.
 have CF:W.frontend_clear(A.lane_store capture)by rewrite -SameSource.
 have[_[InputFU[ClearIff _]]]:=W.capture_controls capture op CP.
 have Zero:=proj2 ClearIff CF. rewrite Zero in InputFU.
 rewrite ex_fu_from_record FU SameSource InputFU. apply P.fit_at_width. exact(size_from_nat 3 0).
Qed.
End Actual.
Print Assumptions m_normal_fu.
Print Assumptions word_add_normal_fu.
End IMNoExceptionArithmeticFU.
