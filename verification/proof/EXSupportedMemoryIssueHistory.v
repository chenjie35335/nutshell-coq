From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTSupportedMemoryIssue EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner EXFunctionFUHistory EXFunctionPacketOrigin.
Module EXSupportedMemoryIssueHistory.
Definition recorded_sources choices initial whole(stores:nat->option Store.t):Prop:=
 forall id source,stores id=Some source ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id source /\is_zero(Store.acc 8324%num source)=false.
Lemma advance_recorded_sources choices initial whole k source stores:
 recorded_sources choices initial whole stores ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k source ->
 recorded_sources choices initial whole(EXFunctionHistory.EXFunctionHistory.record_issue k source stores).
Proof.
 move=> Old Current id issue At. unfold EXFunctionHistory.EXFunctionHistory.record_issue in At.
 case Active:(is_zero(Store.acc 8324%num source))in At;first exact(Old _ _ At).
 case Equal:(Nat.eqb id k)in At;last exact(Old _ _ At).
 apply Nat.eqb_eq in Equal. subst id. injection At as Same. subst issue.
 exact(conj Current Active).
Qed.
Theorem same_trace_recorded_sources q choices initial whole k states tokens stores entry labels cache query output:
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->recorded_sources choices initial whole stores.
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached].
 - move=> id source At. discriminate At.
 - apply(advance_recorded_sources choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores IH).
   exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)).
Qed.
Theorem recorded_memory_issue_fu q choices inputs initial k states tokens stores entry labels cache query output id issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->stores id=Some issue ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) ->Store.acc 8337%num issue=from_nat 3 1.
Proof.
 move=> Initialize Domain History At Memory.
 have[Reached Active]:=same_trace_recorded_sources _ _ _ _ _ _ _ _ _ _ _ _ _ History id issue At.
 destruct Reached as[prefix[future[final[state[Whole[Length[Run[Root Source]]]]]]]].
 destruct prefix as[|sample samples];first discriminate Length.
 have[actual[Actual Typed]]:=DUTSupportedMemoryIssue.DUTSupportedMemoryIssue.execute_memory_issue_fu choices inputs initial sample samples future final Whole Initialize Run Domain.
 rewrite Root in Actual. injection Actual as Same. subst actual.
 have Act:is_zero(Store.acc 8324%num(LoCircuit.LoCircuit.current_values state))=false by rewrite -Source.
 have Mem:MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num(LoCircuit.LoCircuit.current_values state))by rewrite -Source.
 have FU:=Typed Act Mem. rewrite -Source in FU. exact FU.
Qed.
Theorem current_ex_memory_fu q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)id issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->stores id=Some issue ->MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 move=> Initialize Domain History Slot At Memory.
 have FU:=recorded_memory_issue_fu q choices inputs initial k states tokens stores entry labels cache query output id issue Initialize Domain History At Memory.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Current:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)id Slot.
 rewrite At in Current. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Current.
 rewrite Current FU. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat 3 1).
Qed.
Print Assumptions same_trace_recorded_sources.
Print Assumptions recorded_memory_issue_fu.
Print Assumptions current_ex_memory_fu.
End EXSupportedMemoryIssueHistory.
