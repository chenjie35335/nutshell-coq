From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTBranchCaptureFunction DUTBranchSelectedOperands DUTRawRegisterIndex IMCNoExceptionRecordedCaptureClear MInstructionSourceFields MInstructionCaptureFUCause WordAddCaptureCausality EXFunctionFUHistory.
Module IMCNoExceptionBranchFU.












Theorem input_fu_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<6 ->NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0.
Proof.
 move=>Bound Pattern Clear.
 have Raw:NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)in Pattern.
   exact(proj1(DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_fit n _)Pattern). }
 have FU:=proj2(DUTBranchCaptureFunction.DUTBranchCaptureFunction.complete_fields view n Bound Raw).
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 rewrite Zero in FU.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
  (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)
  !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)FU.
Qed.
Section Actual.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)
 (choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices)(inputs:seq(VarOrder.T*seq bits))(initial:firrtl.LoCircuit.LoCircuit.circuit_state)
 (k:nat)(states:firrtl.LoCircuit.LoCircuit.circuit_state)(tokens:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(stores:nat->option Store.t)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)
 (labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture))
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture)
 (previous:firrtl.LoCircuit.LoCircuit.circuit_state)(edge_inputs:seq(VarOrder.T*bits))
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)(owner:nat)(issue:Store.t).
Hypothesis Init:firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:NutProof.IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Hypothesis History:NutProof.EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output.
Hypothesis Slot:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner.
Hypothesis At:stores owner=Some issue.
Hypothesis Reset:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Hypothesis Flush:is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Lemma ex_fu_from_record:
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue).
Proof.
 have Pipeline:=NutProof.EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Current:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices k states tokens stores Origin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in Current. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current. exact Current.
Qed.
Theorem normal_fu n:n<6 ->NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 8378%num issue) ->Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Bound Pattern.
 have[id[source[Reached[Capture[Word[FU FrontendClear]]]]]]:=NutProof.IMCNoExceptionRecordedCaptureClear.IMCNoExceptionRecordedCaptureClear.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init Domain History Slot At Reset Flush.
 rewrite Word in Pattern. apply(proj1(DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_fit n _))in Pattern.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have CP:NutProof.BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))by rewrite -SameSource.
 have CF:MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)by rewrite -SameSource.
 have InputFU:=input_fu_clear capture n Bound CP CF.
 rewrite ex_fu_from_record FU SameSource InputFU. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat 3 0).
Qed.
End Actual.
Print Assumptions normal_fu.
End IMCNoExceptionBranchFU.
