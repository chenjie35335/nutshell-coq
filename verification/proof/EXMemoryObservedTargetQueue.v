From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryObservedCheckerReport EXMemoryCapturedInstructionKind DUTMemoryFunctionSelectedKindFlags MemoryQueueResetRoute MemoryWidthEnableObservedReset.
Module EXMemoryObservedTargetQueue.
Definition target_gate(queue:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(source:Store.t):Prop:=
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid queue)source=[::true] /\
 exists e d f,
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg queue)source=[::e] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg queue)source=[::d] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg queue)source=[::f] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire queue)source=[::negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)].
Section Actual.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem write_enabled_target_queue inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionObservedSupport.MemoryCompletionObservedSupport.observed_completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue r older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle r)older samples past,
 exists captured,
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)r older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 (k=r.+2 \/k=r.+3) /\stores owner=Some issue /\pstores owner=Some issue /\
 pentry=Some captured /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=true /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 target_gate MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualRegisterLane.ActualRegisterLane.lane_store pv) /\
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=true /\
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state pv))=true /\
 ((k=r.+2 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 2 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)) \/
 (k=r.+3 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 3 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\ Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::true])).
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Execution Enabled.
 have H:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ H.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[owner[issue[Slot[At Word]]]]:=MemoryWidthEnabledCheckerOrigin.MemoryWidthEnabledCheckerOrigin.write_enabled_recorded_checker view k tokens stores Origin Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Enabled.
 have Visible:MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
 { change (~~is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true). by rewrite Valid. }
 have CurrentReset:=MemoryWidthEnableObservedReset.MemoryWidthEnableObservedReset.write_enable_reset_clear view Enabled.
 have[d[Member[Kind Mask]]]:=ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.raw_selected_kind view true Valid.
 rewrite Word low_low in Mask;last exact Logic.eq_refl.
 have Ordinary:MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue).
 { exists d. exact(conj Member Mask). }
 destruct(EXMemoryObservedCheckerReport.EXMemoryObservedCheckerReport.same_checker_owner_report MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output owner issue Initialize Along Decode CompleteSupport PendingSupport Execution Slot At Ordinary Visible CurrentReset)as[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[PE1[Time[At1[Entry1[Token[Mode[Backend[Gate[ReportReset Chain]]]]]]]]]]]]]]]]]]]]]].
 have H1:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PE1.
 have CapturedKind:=EXMemoryCapturedInstructionKind.EXMemoryCapturedInstructionKind.same_trace_capture_kind MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial r past1 tokens1 stores1 entry1 labels1 cache1 query1 output1 captured owner issue d Initialize Along H1 Entry1 Token At1 Member Mask.
 rewrite Kind in CapturedKind.
 have Joint:=EXMemorySuccessfulReportOrigin.EXMemorySuccessfulReportOrigin.same_joint _ _ _ _ _ _ _ _ pv1 _ _ _ _ _ _ _ PE1.
 have Flags:=EXMemoryPendingReportFlags.EXMemoryPendingReportFlags.same_execution_pending_flags MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial r old1 samples1 past1 pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1(or_intror Mode).
 have Selected:=DUTMemoryFunctionSelectedKindFlags.DUTMemoryFunctionSelectedKindFlags.selected_queue_matches_capture MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices r past1 tokens1 stores1 entry1 _ _ _ pv1 captured Joint Entry1 CapturedKind Flags.
 unfold EXMemoryEnabledReportOrigin.EXMemoryEnabledReportOrigin.report_gate in Gate. rewrite Selected in Gate.
 have Normal:=MemoryQueueResetRoute.MemoryQueueResetRoute.normal_clear pv1 MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue ReportReset.
 exists owner,issue,r,old1,samples1,past1,tokens1,stores1,entry1,labels1,cache1,query1,output1,pv1,captured.
 exact(conj Slot(conj PE1(conj Time(conj At(conj At1(conj Entry1(conj Token(conj CapturedKind(conj Mode(conj Backend(conj Gate(conj ReportReset(conj Normal Chain))))))))))))).
Qed.
Theorem read_enabled_target_queue inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionObservedSupport.MemoryCompletionObservedSupport.observed_completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue r older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle r)older samples past,
 exists captured,
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)r older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 (k=r.+2 \/k=r.+3) /\stores owner=Some issue /\pstores owner=Some issue /\
 pentry=Some captured /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured=false /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 target_gate MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualRegisterLane.ActualRegisterLane.lane_store pv) /\
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=true /\
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state pv))=true /\
 ((k=r.+2 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 2 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)) \/
 (k=r.+3 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 3 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\ Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::true])).
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Execution Enabled.
 have H:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ H.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[owner[issue[Slot[At Word]]]]:=MemoryWidthEnabledCheckerOrigin.MemoryWidthEnabledCheckerOrigin.read_enabled_recorded_checker view k tokens stores Origin Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view Enabled.
 have Visible:MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
 { change (~~is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true). by rewrite Valid. }
 have CurrentReset:=MemoryWidthEnableObservedReset.MemoryWidthEnableObservedReset.read_enable_reset_clear view Enabled.
 have[d[Member[Kind Mask]]]:=ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.raw_selected_kind view false Valid.
 rewrite Word low_low in Mask;last exact Logic.eq_refl.
 have Ordinary:MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue).
 { exists d. exact(conj Member Mask). }
 destruct(EXMemoryObservedCheckerReport.EXMemoryObservedCheckerReport.same_checker_owner_report MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output owner issue Initialize Along Decode CompleteSupport PendingSupport Execution Slot At Ordinary Visible CurrentReset)as[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[PE1[Time[At1[Entry1[Token[Mode[Backend[Gate[ReportReset Chain]]]]]]]]]]]]]]]]]]]]]].
 have H1:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PE1.
 have CapturedKind:=EXMemoryCapturedInstructionKind.EXMemoryCapturedInstructionKind.same_trace_capture_kind MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial r past1 tokens1 stores1 entry1 labels1 cache1 query1 output1 captured owner issue d Initialize Along H1 Entry1 Token At1 Member Mask.
 rewrite Kind in CapturedKind.
 have Joint:=EXMemorySuccessfulReportOrigin.EXMemorySuccessfulReportOrigin.same_joint _ _ _ _ _ _ _ _ pv1 _ _ _ _ _ _ _ PE1.
 have Flags:=EXMemoryPendingReportFlags.EXMemoryPendingReportFlags.same_execution_pending_flags MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial r old1 samples1 past1 pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1(or_intror Mode).
 have Selected:=DUTMemoryFunctionSelectedKindFlags.DUTMemoryFunctionSelectedKindFlags.selected_queue_matches_capture MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices r past1 tokens1 stores1 entry1 _ _ _ pv1 captured Joint Entry1 CapturedKind Flags.
 unfold EXMemoryEnabledReportOrigin.EXMemoryEnabledReportOrigin.report_gate in Gate. rewrite Selected in Gate.
 have Normal:=MemoryQueueResetRoute.MemoryQueueResetRoute.normal_clear pv1 MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue ReportReset.
 exists owner,issue,r,old1,samples1,past1,tokens1,stores1,entry1,labels1,cache1,query1,output1,pv1,captured.
 exact(conj Slot(conj PE1(conj Time(conj At(conj At1(conj Entry1(conj Token(conj CapturedKind(conj Mode(conj Backend(conj Gate(conj ReportReset(conj Normal Chain))))))))))))).
Qed.
End Actual.
Print Assumptions write_enabled_target_queue.
Print Assumptions read_enabled_target_queue.
End EXMemoryObservedTargetQueue.
