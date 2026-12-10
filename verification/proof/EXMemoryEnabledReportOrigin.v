From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryEnabledSuccessfulCompletion EXMemorySuccessfulReportOrigin EXMemoryPendingReportPresence.
Module EXMemoryEnabledReportOrigin.
Definition report_gate(source:Store.t):Prop:=
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid(DUTMemoryReportPresence.DUTMemoryReportPresence.selected_queue source))source=[::true] /\
 exists e d f,
 let queue:=DUTMemoryReportPresence.DUTMemoryReportPresence.selected_queue source in
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg queue)source=[::e] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg queue)source=[::d] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg queue)source=[::f] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire queue)source=[::negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)].
Section Actual.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem write_enabled_same_execution_report q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue r older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle r)older samples past,
 exists captured,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)r older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 (k=r.+2 \/k=r.+3) /\
 stores owner=Some issue /\pstores owner=Some issue /\
 pentry=Some captured /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 report_gate(ActualRegisterLane.ActualRegisterLane.lane_store pv).
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Execution Enabled.
 destruct(EXMemoryEnabledSuccessfulCompletion.EXMemoryEnabledSuccessfulCompletion.write_enabled_same_execution_success k view q inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport Execution Enabled)as[owner[issue[n[old0[samples0[past0[tokens0[stores0[entry0[labels0[cache0[query0[output0[pv0[PE0[Offset[EX[At[At0[Ordinary[Flow Phase]]]]]]]]]]]]]]]]]]]]].
 destruct(EXMemorySuccessfulReportOrigin.EXMemorySuccessfulReportOrigin.phase_report_same_owner q choices inputs initial n old0 samples0 past0 pv0 tokens0 stores0 entry0 labels0 cache0 query0 output0 owner Initialize Along PendingSupport PE0 EX Phase)as[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[PE1[Time[Entry1[Token[Maps[Mode[Backend Flags]]]]]]]]]]]]]]]]]]]].
 have At1:stores1 owner=Some issue. { rewrite -Maps. exact At0. }
 have Timing:k=r.+2 \/k=r.+3.
 { destruct Time as[Same|Same];rewrite Same in Offset;[left|right];exact Offset. }
 have Present:=EXMemoryPendingReportPresence.EXMemoryPendingReportPresence.pending_input_present pv1 q inputs initial tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1 Mode Backend.
 have Gate:=EXMemoryPendingReportPresence.EXMemoryPendingReportPresence.pending_input_full_gate pv1 q inputs initial tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1 Mode Backend.
 exists owner,issue,r,old1,samples1,past1,tokens1,stores1,entry1,labels1,cache1,query1,output1,pv1,captured.
 exact(conj PE1(conj Timing(conj At(conj At1(conj Entry1(conj Token(conj Mode(conj Backend(conj Present Gate))))))))).
Qed.
Theorem read_enabled_same_execution_report q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue r older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle r)older samples past,
 exists captured,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)r older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 (k=r.+2 \/k=r.+3) /\
 stores owner=Some issue /\pstores owner=Some issue /\
 pentry=Some captured /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store pv)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false /\
 report_gate(ActualRegisterLane.ActualRegisterLane.lane_store pv).
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Execution Enabled.
 destruct(EXMemoryEnabledSuccessfulCompletion.EXMemoryEnabledSuccessfulCompletion.read_enabled_same_execution_success k view q inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport Execution Enabled)as[owner[issue[n[old0[samples0[past0[tokens0[stores0[entry0[labels0[cache0[query0[output0[pv0[PE0[Offset[EX[At[At0[Ordinary[Flow Phase]]]]]]]]]]]]]]]]]]]]].
 destruct(EXMemorySuccessfulReportOrigin.EXMemorySuccessfulReportOrigin.phase_report_same_owner q choices inputs initial n old0 samples0 past0 pv0 tokens0 stores0 entry0 labels0 cache0 query0 output0 owner Initialize Along PendingSupport PE0 EX Phase)as[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[PE1[Time[Entry1[Token[Maps[Mode[Backend Flags]]]]]]]]]]]]]]]]]]]].
 have At1:stores1 owner=Some issue. { rewrite -Maps. exact At0. }
 have Timing:k=r.+2 \/k=r.+3.
 { destruct Time as[Same|Same];rewrite Same in Offset;[left|right];exact Offset. }
 have Present:=EXMemoryPendingReportPresence.EXMemoryPendingReportPresence.pending_input_present pv1 q inputs initial tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1 Mode Backend.
 have Gate:=EXMemoryPendingReportPresence.EXMemoryPendingReportPresence.pending_input_full_gate pv1 q inputs initial tokens1 stores1 entry1 labels1 cache1 query1 output1 Initialize Along PE1 Mode Backend.
 exists owner,issue,r,old1,samples1,past1,tokens1,stores1,entry1,labels1,cache1,query1,output1,pv1,captured.
 exact(conj PE1(conj Timing(conj At(conj At1(conj Entry1(conj Token(conj Mode(conj Backend(conj Present Gate))))))))).
Qed.
End Actual.
Print Assumptions write_enabled_same_execution_report.
Print Assumptions read_enabled_same_execution_report.
End EXMemoryEnabledReportOrigin.
