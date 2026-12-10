From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCheckerConsumptionExecution MemoryWidthEnabledOrdinaryIssue EXSupportedMemoryIssueHistory DUTLSUInputLive.
Module EXMemoryEnabledConsumptionExecution.
Lemma flush_zero_false {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Zero.
 have T:TE.vtyp 7951%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite FastLoSegments.type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct. exact EXForwardFlushEquality.EXForwardFlushEquality.initial_type.
   - exact EXForwardFlushEquality.EXForwardFlushEquality.type_frame. }
 have Member:List.In lo_module_0_stmt_56531(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply EXForwardFlushEquality.EXForwardFlushEquality.pending. cbn[EXForwardFlushEquality.EXForwardFlushEquality.statements List.In];tauto. }
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num Member T.
 rewrite Word in Zero. destruct bit;first discriminate Zero. exact Word.
Qed.
Section Actual.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem write_enabled_same_trace_lsu_consumption q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue n older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)older samples past,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 k=n.+2 /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some owner /\
 stores owner=Some issue /\pstores owner=Some issue /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 3 1 /\
 Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::true] /\
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=true /\
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::false].
Proof.
 move=> Initialize Domain Execution Enabled.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[owner[issue[Slot[At Ordinary]]]]:=MemoryWidthEnabledOrdinaryIssue.MemoryWidthEnabledOrdinaryIssue.write_enabled_ordinary_issue view k tokens stores Origin Enabled.
 destruct(EXMemoryCheckerConsumptionExecution.EXMemoryCheckerConsumptionExecution.checker_same_execution_consumption q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output previous edge_inputs view owner Execution Slot)as[n[older[samples[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Past[Offset[EX[Consume[Reset[Flush Maps]]]]]]]]]]]]]]]]]].
 have PastTrace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past.
 have PastAt:pstores owner=Some issue. { rewrite -Maps. exact At. }
 have FU:=EXSupportedMemoryIssueHistory.EXSupportedMemoryIssueHistory.current_ex_memory_fu q choices inputs initial n past ptokens pstores pentry plabels pcache pquery poutput _ _ _ pv owner issue Initialize Domain PastTrace EX PastAt Ordinary.
 have FlushWord:=flush_zero_false pv Flush.
 have PP:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ PastTrace.
 have PO:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ PP.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices n past ptokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices n past ptokens pstores PO)(ActualFlatEdgeView.ActualFlatEdgeView.view_state pv)(ActualFlatEdgeView.ActualFlatEdgeView.view_root pv).
 have Input:=DUTLSUInputLive.DUTLSUInputLive.same_slot_is_lsu_input _ _ _ _ _ pv ptokens owner Valid EX FU FlushWord.
 exists owner,issue,n,older,samples,past,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pv.
 exact(conj Past(conj Offset(conj EX(conj At(conj PastAt(conj Ordinary(conj FU(conj Input(conj Consume(conj Reset FlushWord)))))))))).
Qed.
Theorem read_enabled_same_trace_lsu_consumption q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue n older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)older samples past,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 k=n.+2 /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some owner /\
 stores owner=Some issue /\pstores owner=Some issue /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 3 1 /\
 Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::true] /\
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=true /\
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::false].
Proof.
 move=> Initialize Domain Execution Enabled.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[owner[issue[Slot[At Ordinary]]]]:=MemoryWidthEnabledOrdinaryIssue.MemoryWidthEnabledOrdinaryIssue.read_enabled_ordinary_issue view k tokens stores Origin Enabled.
 destruct(EXMemoryCheckerConsumptionExecution.EXMemoryCheckerConsumptionExecution.checker_same_execution_consumption q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output previous edge_inputs view owner Execution Slot)as[n[older[samples[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Past[Offset[EX[Consume[Reset[Flush Maps]]]]]]]]]]]]]]]]]].
 have PastTrace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past.
 have PastAt:pstores owner=Some issue. { rewrite -Maps. exact At. }
 have FU:=EXSupportedMemoryIssueHistory.EXSupportedMemoryIssueHistory.current_ex_memory_fu q choices inputs initial n past ptokens pstores pentry plabels pcache pquery poutput _ _ _ pv owner issue Initialize Domain PastTrace EX PastAt Ordinary.
 have FlushWord:=flush_zero_false pv Flush.
 have PP:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ PastTrace.
 have PO:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ PP.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices n past ptokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices n past ptokens pstores PO)(ActualFlatEdgeView.ActualFlatEdgeView.view_state pv)(ActualFlatEdgeView.ActualFlatEdgeView.view_root pv).
 have Input:=DUTLSUInputLive.DUTLSUInputLive.same_slot_is_lsu_input _ _ _ _ _ pv ptokens owner Valid EX FU FlushWord.
 exists owner,issue,n,older,samples,past,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pv.
 exact(conj Past(conj Offset(conj EX(conj At(conj PastAt(conj Ordinary(conj FU(conj Input(conj Consume(conj Reset FlushWord)))))))))).
Qed.
End Actual.
Print Assumptions write_enabled_same_trace_lsu_consumption.
Print Assumptions read_enabled_same_trace_lsu_consumption.
End EXMemoryEnabledConsumptionExecution.
