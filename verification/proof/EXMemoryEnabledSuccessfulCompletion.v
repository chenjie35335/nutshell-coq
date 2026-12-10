From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryEnabledConsumptionExecution EXMemoryCompletionSupportedControls DUTLSUReverseCompletionSelect DUTLSUReverseCompletionInner.
Module EXMemoryEnabledSuccessfulCompletion.
Definition successful_phase(source:Store.t):Prop:=
 (Store.acc 45243%num source=from_nat 2 2 /\is_zero(Store.acc 1068%num source)=false) \/Store.acc 45243%num source=from_nat 2 3.
Section Actual.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem write_enabled_same_execution_success q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue n older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)older samples past,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 k=n.+2 /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some owner /\
 stores owner=Some issue /\pstores owner=Some issue /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) /\
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state pv)ptokens pentry pcache pquery poutput /\
 successful_phase(ActualRegisterLane.ActualRegisterLane.lane_store pv).
Proof.
 move=> Initialize Along Decode Support Execution Enabled.
 destruct(EXMemoryEnabledConsumptionExecution.EXMemoryEnabledConsumptionExecution.write_enabled_same_trace_lsu_consumption k view q inputs initial tokens stores entry labels cache query output Initialize Decode Execution Enabled)as[owner[issue[n[older[samples[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Past[Offset[EX[At[PastAt[Ordinary[FU[Input[Consume[Reset Flush]]]]]]]]]]]]]]]]]]]]]]]].
 have[Flow[Idle[Trap Function]]]:=EXMemoryCompletionSupportedControls.EXMemoryCompletionSupportedControls.same_execution_controls q choices inputs initial n older samples past pv ptokens pstores pentry plabels pcache pquery poutput Initialize Along Support Past Input Consume Reset.
 have Complete:=DUTLSUReverseCompletionSelect.DUTLSUReverseCompletionSelect.selected_lsu_active pv FU Consume.
 have Active:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false by rewrite Input.
 have Width:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow.
 destruct Function as[b0[b1[b2[b3[b4[b6 Function]]]]]].
 have Phase:=DUTLSUReverseCompletionInner.DUTLSUReverseCompletionInner.selected_completion_phase pv b0 b1 b2 b3 b4 b6 Width Idle Function Active Trap Complete.
 exists owner,issue,n,older,samples,past,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pv.
 exact(conj Past(conj Offset(conj EX(conj At(conj PastAt(conj Ordinary(conj Flow Phase))))))).
Qed.
Theorem read_enabled_same_execution_success q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue n older samples past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)older samples past,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older samples past pv ptokens pstores pentry plabels pcache pquery poutput /\
 k=n.+2 /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ptokens=Some owner /\
 stores owner=Some issue /\pstores owner=Some issue /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) /\
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state pv)ptokens pentry pcache pquery poutput /\
 successful_phase(ActualRegisterLane.ActualRegisterLane.lane_store pv).
Proof.
 move=> Initialize Along Decode Support Execution Enabled.
 destruct(EXMemoryEnabledConsumptionExecution.EXMemoryEnabledConsumptionExecution.read_enabled_same_trace_lsu_consumption k view q inputs initial tokens stores entry labels cache query output Initialize Decode Execution Enabled)as[owner[issue[n[older[samples[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Past[Offset[EX[At[PastAt[Ordinary[FU[Input[Consume[Reset Flush]]]]]]]]]]]]]]]]]]]]]]]].
 have[Flow[Idle[Trap Function]]]:=EXMemoryCompletionSupportedControls.EXMemoryCompletionSupportedControls.same_execution_controls q choices inputs initial n older samples past pv ptokens pstores pentry plabels pcache pquery poutput Initialize Along Support Past Input Consume Reset.
 have Complete:=DUTLSUReverseCompletionSelect.DUTLSUReverseCompletionSelect.selected_lsu_active pv FU Consume.
 have Active:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store pv))=false by rewrite Input.
 have Width:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow.
 destruct Function as[b0[b1[b2[b3[b4[b6 Function]]]]]].
 have Phase:=DUTLSUReverseCompletionInner.DUTLSUReverseCompletionInner.selected_completion_phase pv b0 b1 b2 b3 b4 b6 Width Idle Function Active Trap Complete.
 exists owner,issue,n,older,samples,past,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pv.
 exact(conj Past(conj Offset(conj EX(conj At(conj PastAt(conj Ordinary(conj Flow Phase))))))).
Qed.
End Actual.
Print Assumptions write_enabled_same_execution_success.
Print Assumptions read_enabled_same_execution_success.
End EXMemoryEnabledSuccessfulCompletion.
