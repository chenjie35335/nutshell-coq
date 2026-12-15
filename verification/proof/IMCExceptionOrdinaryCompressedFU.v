From NutProof Require IMCExceptionCleanOwner IMCExceptionOrdinaryCEBreakActiveExclusion.
From NutProof Require FrontendIMCLegalInstructionDomain.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCLegalInstructionDomain DUTIMCLegalCompressedNormalFU IMCLegalCompressedCaptureFU MInstructionSourceFields MInstructionCaptureFUCause WordAddCaptureCausality EXFunctionFUHistory.
Module IMCExceptionOrdinaryCompressedFU.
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
Theorem normal_not_fu3:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(Store.acc 8378%num issue) ->Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 3.
Proof.
 move=>Pattern.
 case BreakEq:(low 16(Store.acc 8378%num issue)==from_nat 16 36866).
 - move/eqP:BreakEq=>Break.
   exact(IMCExceptionOrdinaryCEBreakActiveExclusion.IMCExceptionOrdinaryCEBreakActiveExclusion.break_cannot_be_fu3 q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init Domain History Slot At Reset Flush Break).
 have NotBreak:low 16(Store.acc 8378%num issue)<>from_nat 16 36866.
 { move=>Same. rewrite Same eqxx in BreakEq. discriminate BreakEq. }
 have[id[source[Reached[Capture[Word[FU[FrontendClear _]]]]]]]:=IMCExceptionCleanOwner.IMCExceptionCleanOwner.current_ex_capture_clear q choices inputs initial k states tokens stores entry labels cache query output previous edge_inputs view owner issue Init (proj1 Domain) History Slot At Reset Flush (proj2 Domain).
 rewrite Word in Pattern.
 have SourceC:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(Store.acc 3388%num source).
 { move:Pattern. unfold FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:16<=64)). exact(fun X=>X). }
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have SourceNotBreak:low 16(Store.acc 3388%num source)<>from_nat 16 36866.
 { move=>Same. apply NotBreak. rewrite Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:16<=64)). exact Same. }
 have Ordinary:=DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.from_legal_not_break _ SourceC SourceNotBreak.
 have CP:DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.ordinary_c_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))by rewrite -SameSource.
 have CF:MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(ActualRegisterLane.ActualRegisterLane.lane_store capture)by rewrite -SameSource.
 have InputFU:=IMCLegalCompressedCaptureFU.IMCLegalCompressedCaptureFU.input_not_fu3 capture CP CF.
 rewrite ex_fu_from_record FU SameSource ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. exact InputFU.
Qed.
End Actual.
End IMCExceptionOrdinaryCompressedFU.
