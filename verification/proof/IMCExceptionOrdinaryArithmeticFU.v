From NutProof Require IMCExceptionCleanOwner.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionSourceFields MInstructionCaptureFUCause WordAddCaptureCausality EXFunctionFUHistory.
Module IMCExceptionOrdinaryArithmeticFU.
Section Actual.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)
 (choices:LoFormalExpr.LoFormalExpr.invalid_choices)(inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state)
 (k:nat)(states:LoCircuit.LoCircuit.circuit_state)(tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(stores:nat->option Store.t)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)
 (labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture))
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture)
 (previous:LoCircuit.LoCircuit.circuit_state)(edge_inputs:seq(VarOrder.T*bits))
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)(owner:nat)(issue:Store.t).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true).
Hypothesis History:EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output.
Hypothesis Slot:EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner.
Hypothesis At:stores owner=Some issue.
Hypothesis Reset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Hypothesis Flush:is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Lemma ex_fu_from_record:
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue).
Proof.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Current:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in Current. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current. exact Current.
Qed.
Theorem m_normal_fu op:MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 8378%num issue) ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2.
Proof.
 move=>Pattern.
 have[id[source[Reached[Capture[Word[FU[FrontendClear _]]]]]]]:=IMCExceptionCleanOwner.IMCExceptionCleanOwner.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init (proj1 Domain) History Slot At Reset Flush (proj2 Domain).
 rewrite Word in Pattern. apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have CP:MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))by rewrite -SameSource.
 have CF:MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(ActualRegisterLane.ActualRegisterLane.lane_store capture)by rewrite -SameSource.
 have InputFU:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_input_fu_two_iff capture op CP)CF.
 rewrite ex_fu_from_record FU SameSource InputFU. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat 3 2).
Qed.
Theorem word_add_normal_fu op:WordAddCaptureCausality.WordAddCaptureCausality.pattern op(Store.acc 8378%num issue) ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern.
 have[id[source[Reached[Capture[Word[FU[FrontendClear _]]]]]]]:=IMCExceptionCleanOwner.IMCExceptionCleanOwner.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init (proj1 Domain) History Slot At Reset Flush (proj2 Domain).
 rewrite Word in Pattern. apply(proj1(WordAddCaptureCausality.WordAddCaptureCausality.pattern_fit op _))in Pattern.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have CP:WordAddCaptureCausality.WordAddCaptureCausality.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))by rewrite -SameSource.
 have CF:WordAddCaptureCausality.WordAddCaptureCausality.frontend_clear(ActualRegisterLane.ActualRegisterLane.lane_store capture)by rewrite -SameSource.
 have[_[InputFU[ClearIff _]]]:=WordAddCaptureCausality.WordAddCaptureCausality.capture_controls capture op CP.
 have Zero:=proj2 ClearIff CF. rewrite Zero in InputFU.
 rewrite ex_fu_from_record FU SameSource InputFU. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat 3 0).
Qed.
End Actual.
End IMCExceptionOrdinaryArithmeticFU.
