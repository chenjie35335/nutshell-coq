From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCLegalNoExceptionExecutionDomain IMCLegalNoExceptionMemoryTrapSupports IMCLegalNoExceptionObservedMemoryFU MemoryCompletionObservedSupport EXMemoryReachedLSUControls EXMemoryEnabledReportOrigin EXMemoryReportExecutionAncestorConsumption EXMemoryReportExecutionAncestorHeadSuccessful.
Module EXMemoryIMCLegalNoExceptionCheckerReport.
Theorem same_checker_owner_report q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view)=true ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists r previous samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle r)previous samples past,
 exists captured,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)r previous samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 (k=r.+2 \/k=r.+3) /\pstores owner=Some issue /\
 pentry=Some captured /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 EXMemoryEnabledReportOrigin.EXMemoryEnabledReportOrigin.report_gate(ActualRegisterLane.ActualRegisterLane.lane_store pv) /\
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=true /\
 ((k=r.+2 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 2 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)) \/
 (k=r.+3 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 3 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\ Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=[::true])).
Proof.
 move=> Initialize Along Domain Execution Checker At Ordinary ReferenceVisible CurrentReset.
 have CompleteSupport:=IMCLegalNoExceptionMemoryTrapSupports.IMCLegalNoExceptionMemoryTrapSupports.observed_completion_no_trap choices inputs initial Initialize Domain.
 have PendingSupport:=IMCLegalNoExceptionMemoryTrapSupports.IMCLegalNoExceptionMemoryTrapSupports.memory_no_trap choices inputs initial Initialize Domain.
 destruct(EXMemoryReportExecutionAncestorConsumption.EXMemoryReportExecutionAncestorConsumption.checker_same_execution_consumption q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output older edge_inputs view owner Execution Checker)as[n[old0[samples0[past0[tokens0[stores0[entry0[labels0[cache0[query0[output0[pv0[PE0[Offset[EX[Consume[Reset[Flush[Maps0 Chain0]]]]]]]]]]]]]]]]]]].
 have At0:stores0 owner=Some issue. { rewrite -Maps0. exact At. }
 have H0:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PE0.
 have FU:=IMCLegalNoExceptionObservedMemoryFU.IMCLegalNoExceptionObservedMemoryFU.current_ex_memory_fu q choices inputs initial n past0 tokens0 stores0 entry0 labels0 cache0 query0 output0 _ _ pv0 owner issue Initialize Domain H0 EX At0 Ordinary Reset Flush.
 have FlushWord:=EXMemoryEnabledConsumptionExecution.EXMemoryEnabledConsumptionExecution.flush_zero_false pv0 Flush.
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n past0 tokens0 stores0 entry0 labels0 cache0 query0 output0 _ _ _ pv0 H0.
 have Input:=DUTLSUInputLive.DUTLSUInputLive.same_slot_is_lsu_input _ _ _ _ _ pv0 tokens0 owner Valid EX FU FlushWord.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial n old0 samples0 past0 pv0 tokens0 stores0 entry0 labels0 cache0 query0 output0 Initialize Along PE0.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ H0(ActualFlatEdgeView.ActualFlatEdgeView.view_state pv0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root pv0).
 have InputActive:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store pv0))=false by rewrite Input.
 have[Idle Function]:=EXMemoryReachedLSUControls.EXMemoryReachedLSUControls.reached_active_controls choices inputs initial n _ Initialize Along Reached InputActive.
 have Observed:MemoryCompletionObservedSupport.MemoryCompletionObservedSupport.observed_window q choices inputs initial
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv0 tokens0 stores0 entry0 labels0 cache0 query0 output0)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)owner issue.
 { exact(conj Chain0(conj EX(conj Checker(conj At0(conj Ordinary(conj(conj InputActive(conj Consume Reset))(conj ReferenceVisible CurrentReset))))))). }
 have Trap:=CompleteSupport q
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv0 tokens0 stores0 entry0 labels0 cache0 query0 output0)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)owner issue Observed.
 have Complete:=DUTLSUReverseCompletionSelect.DUTLSUReverseCompletionSelect.selected_lsu_active pv0 FU Consume.
 have Active:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store pv0))=false by rewrite Input.
 have Width:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow.
 destruct Function as[b0[b1[b2[b3[b4[b6 Function]]]]]].
 have Phase:=DUTLSUReverseCompletionInner.DUTLSUReverseCompletionInner.selected_completion_phase pv0 b0 b1 b2 b3 b4 b6 Width Idle Function Active Trap Complete.
 destruct(EXMemoryReportExecutionAncestorHeadSuccessful.EXMemoryReportExecutionAncestorHeadSuccessful.phase_report_same_owner q choices inputs initial n old0 samples0 past0 pv0 tokens0 stores0 entry0 labels0 cache0 query0 output0 owner Initialize Along PendingSupport PE0 EX Reset Phase)as[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[PE1[Time[Entry1[Token[Maps1[Mode[Backend[Flags[ReportReset ReportChain]]]]]]]]]]]]]]]]]]]]]].
 have At1:stores1 owner=Some issue. { rewrite -Maps1. exact At0. }
 have Timing:k=r.+2 \/k=r.+3.
 { destruct Time as[Same|Same];rewrite Same in Offset;[left|right];exact Offset. }
 have Present:=EXMemoryPendingReportPresence.EXMemoryPendingReportPresence.pending_input_present pv1 q inputs initial tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1 Mode Backend.
 have Gate:=EXMemoryPendingReportPresence.EXMemoryPendingReportPresence.pending_input_full_gate pv1 q inputs initial tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1 Mode Backend.
 have Chain:
 ((k=r.+2 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 2
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)) \/
 (k=r.+3 /\ EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 3
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\ Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store pv1)=[::true])).
 { destruct ReportChain as[[Same Anc]|[Same[Anc PartialWord]]].
   - left. split. { rewrite -Same. exact Offset. }
     exact(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.compose q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 0 2 _ _ _ Anc Chain0).
   - right. split. { rewrite -Same. exact Offset. }
     split;last exact PartialWord. exact(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.compose q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) 1 2 _ _ _ Anc Chain0). }
 exists r,old1,samples1,past1,tokens1,stores1,entry1,labels1,cache1,query1,output1,pv1,captured.
 split;first exact PE1. split;first exact Timing. split;first exact At1.
 split;first exact Entry1. split;first exact Token. split;first exact Mode.
 split;first exact Backend. split;first exact(conj Present Gate).
 split;first exact ReportReset. exact Chain.
Qed.

End EXMemoryIMCLegalNoExceptionCheckerReport.
