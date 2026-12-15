From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRExceptionCapturedPayload CSRExceptionCaptureFields CSRExceptionEXHistory EXSupportedMemoryIssueHistory DUTQueuePacketExecutionPrefixes DUTQueueOriginView DUTQueueFUFunctionOriginIssue DUTQueueIssueOrigin DUTQueueNoSecondCapture EXMemoryRequestPipelineExecution.
Module IMRecordedCaptureLocal.








Definition local_source choices initial whole(issue:Store.t):Prop:=
 exists id source,
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 Store.acc 8337%num issue=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source) /\
 Store.acc(CSRExceptionEXHistory.CSRExceptionEXHistory.source 3)issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num source) /\
 Store.acc(CSRExceptionEXHistory.CSRExceptionEXHistory.source 14)issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48497%num source).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* Instruction, FU and both exception fields are read from the same physical
   queue origin at the same issue; this strengthens the old local-source cut. *)
Theorem execute_issue_source choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists state,LoCircuit.LoCircuit.state_at[::]final=Some state /\
 (is_zero(Store.acc 8324%num(LoCircuit.LoCircuit.current_values state))=false ->
 local_source choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(LoCircuit.LoCircuit.current_values state)).
Proof.
 move=>Whole Initialize Run.
 have[last[origins[History Sources]]]:=DUTQueuePacketExecutionPrefixes.DUTQueuePacketExecutionPrefixes.execute_nonempty choices(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial sample samples final Initialize Run.
 have[previous[now[view Evaluate]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 move=>Issue.
 have[slot[Bound[Index[Word[Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices last previous now final origins view History.
 have Tail:to_nat(Store.acc 312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 have[id[second[source[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices last previous now final origins view History Issue.
 rewrite Tail in At.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have Payload:=CSRExceptionCapturedPayload.CSRExceptionCapturedPayload.actual_captured_fields choices last previous now final origins view slot id false source History Bound Index At.
 have SourceWord:Store.acc 8378%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source)by rewrite Word At.
 have SourceFU:Store.acc 8337%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source)by rewrite FU At.
 have Reached:=Sources slot id false source At.
 change(DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(sample::samples)id source)in Reached.
 have Extended:=EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend choices initial(sample::samples)future id source Reached.
 rewrite -Whole in Extended.
 have Saved:=Capture.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[capture[CapHistory[SameSource Event]]]]]]].
 have P3:=Payload 3(erefl true).
 have P14:=Payload 14(erefl true).
 have Fields3:=CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 3(erefl true).
 have Fields14:=CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 14(erefl true).
 have Fault3:Store.acc(CSRExceptionEXHistory.CSRExceptionEXHistory.source 3)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num source).
 { rewrite P3 SameSource Fields3. cbn[CSRExceptionCaptureFields.CSRExceptionCaptureFields.remaining]. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _). }
 have Fault14:Store.acc(CSRExceptionEXHistory.CSRExceptionEXHistory.source 14)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48497%num source).
 { rewrite P14 SameSource Fields14. cbn[CSRExceptionCaptureFields.CSRExceptionCaptureFields.remaining]. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _). }
 exists id,source. split;first exact Extended. split;first exact Saved.
 split;first exact SourceWord. split;first exact SourceFU. split;first exact Fault3. exact Fault14.
Qed.
Theorem recorded_source q choices inputs initial k states tokens stores entry labels cache query output owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 stores owner=Some issue ->
 local_source choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)issue.
Proof.
 move=>Init History At.
 have[Reached Active]:=EXSupportedMemoryIssueHistory.EXSupportedMemoryIssueHistory.same_trace_recorded_sources _ _ _ _ _ _ _ _ _ _ _ _ _ History owner issue At.
 destruct Reached as[prefix[future[final[state[Whole[Length[Run[Root Source]]]]]]]].
 destruct prefix as[|sample samples];first discriminate Length.
 have[actual[Actual Local]]:=execute_issue_source choices inputs initial sample samples future final Whole Init Run.
 rewrite Root in Actual. injection Actual as Same. subst actual.
 have Issue:is_zero(Store.acc 8324%num(LoCircuit.LoCircuit.current_values state))=false by rewrite -Source.
 have Captured:=Local Issue. by rewrite -Source in Captured.
Qed.
End IMRecordedCaptureLocal.
Print Assumptions IMRecordedCaptureLocal.recorded_source.
