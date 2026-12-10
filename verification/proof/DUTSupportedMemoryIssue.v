From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryRawFUSelection MemoryProofSupportLayers DUTRawRegisterIndex DUTQueuePacketExecutionPrefixes DUTQueueOriginView DUTQueueFUFunctionOriginIssue DUTQueueIssueOrigin DUTQueueNoSecondCapture EXMemoryRequestPipelineExecution.
Module DUTSupportedMemoryIssue.
Theorem captured_word_fu_one {choices phase previous edge_inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1.
Proof.
 move=>[d[Member Pattern]]Clear.
 apply(DUTMemoryRawFUSelection.DUTMemoryRawFUSelection.raw_memory_fu_one view d Member);last exact Clear.
 rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern.
 exact Pattern.
Qed.
Theorem execute_memory_issue_fu choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 exists state,LoCircuit.LoCircuit.state_at[::]final=Some state /\
 (is_zero(Store.acc 8324%num(LoCircuit.LoCircuit.current_values state))=false ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num(LoCircuit.LoCircuit.current_values state)) ->Store.acc 8337%num(LoCircuit.LoCircuit.current_values state)=from_nat 3 1).
Proof.
 move=> Whole Initialize Run Domain.
 have[last[origins[History Sources]]]:=DUTQueuePacketExecutionPrefixes.DUTQueuePacketExecutionPrefixes.execute_nonempty choices(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial sample samples final Initialize Run.
 have[previous[now[view Evaluate]]]:=DUTQueueOriginView.DUTQueueOriginView.history_view _ _ _ _ History.
 exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 move=> Issue[d[Member Pattern]].
 have[slot[Bound[Index[Word[Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices last previous now final origins view History.
 have Tail:to_nat(Store.acc 312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 have[id[second[source[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices last previous now final origins view History Issue.
 rewrite Tail in At.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have SourceWord:Store.acc 8378%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source).
 { rewrite Word At. reflexivity. }
 have SourceMemory:MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 3388%num source).
 { exists d. split;first exact Member.
   rewrite SourceWord ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have Reached:=Sources slot id false source At.
 change(DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(sample::samples)id source)in Reached.
 have Extended:=EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend choices initial(sample::samples)future id source Reached.
 rewrite -Whole in Extended.
 have Clear:=Domain id source Extended Capture SourceMemory.
 destruct Capture as[cap_previous[cap_inputs[cap_states[cap_origins[cap_view[CapHistory[SameSource Rest]]]]]]].
 have CapturedMemory:MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store cap_view)).
 { rewrite -SameSource. exact SourceMemory. }
 have CapturedClear:MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear(ActualRegisterLane.ActualRegisterLane.lane_store cap_view).
 { rewrite -SameSource. exact Clear. }
 have Actual:=captured_word_fu_one cap_view CapturedMemory CapturedClear.
 rewrite FU At. change(LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source)=from_nat 3 1).
 rewrite SameSource. exact Actual.
Qed.
Print Assumptions execute_memory_issue_fu.
End DUTSupportedMemoryIssue.
