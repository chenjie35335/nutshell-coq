From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTSupportedMemoryIssue EXSupportedMemoryIssueHistory MemoryWidthEnabledOrdinaryIssue MemoryWidthEnabledOwnerClassification EXMemoryReportExecutionAncestorConsumption EXMemoryReportExecutionAncestorFacts.
Module MemoryWidthEnabledCaptureLocal.








Definition local_capture_source choices initial whole (issue:Store.t):Prop:=
 exists capture_cycle source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole capture_cycle source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices capture_cycle false source /\
 NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 3388%num source) /\
 Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 Store.acc 8337%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source) /\
 (NutProof.MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear source ->Store.acc 8337%num issue=from_nat 3 1).
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
(* Recover the unique actual packet source before invoking any capture-time
   interrupt/exception restriction. Only this source's decode_clear is needed. *)
Theorem execute_memory_issue_capture_local choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at[::]final=Some state /\
 (is_zero(Store.acc 8324%num(firrtl.LoCircuit.LoCircuit.current_values state))=false ->
 NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num(firrtl.LoCircuit.LoCircuit.current_values state)) ->
 local_capture_source choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(firrtl.LoCircuit.LoCircuit.current_values state)).
Proof.
 move=>Whole Initialize Run.
 have[last[origins[History Sources]]]:=DUTQueuePacketExecutionPrefixes.DUTQueuePacketExecutionPrefixes.execute_nonempty choices(head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial sample samples final Initialize Run.
 have[previous[now[view Evaluate]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 move=>Issue[d[Member Pattern]].
 have[slot[Bound[Index[Word[Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices last previous now final origins view History.
 have Tail:to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 have[id[second[source[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices last previous now final origins view History Issue.
 rewrite Tail in At.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have SourceWord:Store.acc 8378%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source).
 { rewrite Word At. reflexivity. }
 have SourceFU:Store.acc 8337%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source).
 { rewrite FU At. reflexivity. }
 have SourceMemory:NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 3388%num source).
 { exists d. split;first exact Member.
   rewrite SourceWord ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have Reached:=Sources slot id false source At.
 change(DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(sample::samples)id source)in Reached.
 have Extended:=EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend choices initial(sample::samples)future id source Reached.
 rewrite -Whole in Extended.
 exists id,source. split;first exact Extended. split;first exact Capture.
 split;first exact SourceMemory. split;first exact SourceWord. split;first exact SourceFU.
 move=>Clear.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[cap_view[CapHistory[SameSource Rest]]]]]]].
 have CapturedMemory:NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store cap_view))by rewrite -SameSource.
 have CapturedClear:NutProof.MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store cap_view)by rewrite -SameSource.
 have Actual:=DUTSupportedMemoryIssue.DUTSupportedMemoryIssue.captured_word_fu_one cap_view CapturedMemory CapturedClear.
 rewrite SourceFU SameSource. exact Actual.
Qed.
Theorem recorded_memory_capture_local q choices inputs initial k states tokens stores entry labels cache query output id issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 stores id=Some issue ->NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) ->
 local_capture_source choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)issue.
Proof.
 move=>Initialize History At Memory.
 have[Reached Active]:=EXSupportedMemoryIssueHistory.EXSupportedMemoryIssueHistory.same_trace_recorded_sources _ _ _ _ _ _ _ _ _ _ _ _ _ History id issue At.
 destruct Reached as[prefix[future[final[state[Whole[Length[Run[Root Source]]]]]]]].
 destruct prefix as[|sample samples];first discriminate Length.
 have[actual[Actual Local]]:=execute_memory_issue_capture_local choices inputs initial sample samples future final Whole Initialize Run.
 rewrite Root in Actual. injection Actual as Same. subst actual.
 have Issue:is_zero(Store.acc 8324%num(firrtl.LoCircuit.LoCircuit.current_values state))=false by rewrite -Source.
 have Ordinary:NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num(firrtl.LoCircuit.LoCircuit.current_values state))by rewrite -Source.
 have Captured:=Local Issue Ordinary. rewrite -Source in Captured. exact Captured.
Qed.
(* Original78/81 enable recovers the current issue and its one historical
   capture. No all-captures decode-clear predicate is required. *)
Theorem enabled_recorded_capture_local q choices inputs initial k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable(MemoryWidthEnabledOwnerClassification.MemoryWidthEnabledOwnerClassification.assertion_index q))lo_module_0_ports lo_module_0_stmts(MemoryWidthEnabledOwnerClassification.MemoryWidthEnabledOwnerClassification.assertion_enable q)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\stores owner=Some issue /\
 NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) /\
 local_capture_source choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)issue.
Proof.
 move=>Initialize E Enabled.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Recorded:exists owner issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\stores owner=Some issue /\NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue).
 { destruct q.
   - exact(MemoryWidthEnabledOrdinaryIssue.MemoryWidthEnabledOrdinaryIssue.read_enabled_ordinary_issue view k tokens stores Origin Enabled).
   - exact(MemoryWidthEnabledOrdinaryIssue.MemoryWidthEnabledOrdinaryIssue.write_enabled_ordinary_issue view k tokens stores Origin Enabled). }
 destruct Recorded as[owner[issue[Slot[At Ordinary]]]].
 exists owner,issue. split;first exact Slot. split;first exact At. split;first exact Ordinary.
 exact(recorded_memory_capture_local q choices inputs initial k states tokens stores entry labels cache query output owner issue Initialize History At Ordinary).
Qed.
(* The original enabled checker recovers its exact earlier EX consumption.
   The only decode-clear implication is for the one historical capture
   identified above; no global uninterrupted-captures condition is used. *)
Theorem enabled_consumption_local_decode q choices inputs initial k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable(MemoryWidthEnabledOwnerClassification.MemoryWidthEnabledOwnerClassification.assertion_index q))lo_module_0_ports lo_module_0_stmts(MemoryWidthEnabledOwnerClassification.MemoryWidthEnabledOwnerClassification.assertion_enable q)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue capture_cycle source consume,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\stores owner=Some issue /\
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consume /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)2 consume(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices consume)=Some owner /\
 is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices consume)))=false /\
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices consume)))=true /\
 is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices consume)))=true /\
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)capture_cycle source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices capture_cycle false source /\
 NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 3388%num source) /\
 Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 Store.acc 8337%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source) /\
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices consume))=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue) /\
 (NutProof.MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear source ->Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices consume))=from_nat 3 1).
Proof.
 move=>Initialize E Enabled.
 have[owner[issue[Checker[At[Ordinary Local]]]]]:=enabled_recorded_capture_local q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize E Enabled.
 destruct Local as[capture_cycle[source[Reached[Capture[SourceMemory[SourceWord[SourceFU ClearFU]]]]]]].
 have[n[older[i0[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[PE[Offset[EX[Consume[Reset[Flush[Maps Chain]]]]]]]]]]]]]]]]]]]:=EXMemoryReportExecutionAncestorConsumption.EXMemoryReportExecutionAncestorConsumption.checker_same_execution_consumption q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output previous edge_inputs view owner E Checker.
 have PastAt:pstores owner=Some issue by rewrite <-Maps.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PE.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Current:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ Origin(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state pv)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root pv)owner EX.
 rewrite PastAt in Current. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current.
 exists owner,issue,capture_cycle,source,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput).
 split;first exact Checker. split;first exact At. split;first exact PE. split;first exact Chain.
 split;first exact EX. split;first exact Consume. split;first exact Reset. split;first exact Flush.
 split;first exact Reached. split;first exact Capture. split;first exact SourceMemory.
 split;first exact SourceWord. split;first exact SourceFU. split;first exact Current.
 move=>Clear. change(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 3 1).
 rewrite Current(ClearFU Clear). apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat 3 1).
Qed.
Print Assumptions enabled_recorded_capture_local.
Print Assumptions enabled_consumption_local_decode.
End MemoryWidthEnabledCaptureLocal.
