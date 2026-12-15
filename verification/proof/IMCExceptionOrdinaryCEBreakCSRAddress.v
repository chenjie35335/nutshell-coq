From NutProof Require IMCExceptionCleanOwner.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTIMCLegalNormalFU3SystemInstruction DUTEcallCaptureValues DUTBreakCaptureValues CEBreakCaptureValues FrontendIMCOwnerExecution EXSupportedMemoryIssueHistory CSRSelectedImmediateHistory.
From NutProof Require DUTIMCLegalCompressedNormalFU MInstructionCaptureFUCause EXFunctionFUHistory.
Module IMCExceptionOrdinaryCEBreakCSRAddress.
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
Theorem actual_cbreak_address:
 low 16(Store.acc 8378%num issue)=from_nat 16 36866 ->
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_N 12 1.
Proof.
 move=>Break.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[id[source[Reached[Capture[Word[FU[FrontendClear[Kind Immediate]]]]]]]]:=IMCExceptionCleanOwner.IMCExceptionCleanOwner.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init (proj1 Domain) History Slot At Reset Flush (proj2 Domain).
 rewrite Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:16<=64))in Break.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have Guard:=DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.break_from_low16 _ Break.
 rewrite SameSource in Guard.
 have[CK CI]:=CEBreakCaptureValues.CEBreakCaptureValues.actual_capture0 capture Guard.
 have IssueKind:Store.acc 8102%num issue=[::true]by rewrite Kind SameSource CK.
 have Address:=CSRSelectedImmediateHistory.CSRSelectedImmediateHistory.same_owner_immediate choices k states tokens stores previous edge_inputs view owner issue Origin Slot At IssueKind.
 rewrite Immediate SameSource CI in Address. exact Address.
Qed.
End Actual.
Print Assumptions actual_cbreak_address.
End IMCExceptionOrdinaryCEBreakCSRAddress.
