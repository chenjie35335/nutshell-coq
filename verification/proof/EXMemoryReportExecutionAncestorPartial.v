From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor EXMemoryPendingFlowExecution DUTLSUReversePartialEntry.
Module EXMemoryReportExecutionAncestorPartial.
Theorem partial_same_execution_predecessor q choices inputs initial k states tokens stores entry labels cache query output older edge_inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states current tokens stores entry labels cache query output ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=from_nat 2 3 ->
 exists n old inputs0 past ptokens pstores pentry plabels pcache pquery poutput,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)old inputs0 past,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n old inputs0 past view ptokens pstores pentry plabels pcache pquery poutput /\
 k=n.+1 /\ older=past /\
 tokens=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens n(ActualRegisterLane.ActualRegisterLane.lane_store view)ptokens /\
 stores=EXFunctionHistory.EXFunctionHistory.record_issue n(ActualRegisterLane.ActualRegisterLane.lane_store view)pstores /\
 entry=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n(ActualRegisterLane.ActualRegisterLane.lane_store view)ptokens pentry /\
 cache=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance n(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)ptokens pcache /\
 query=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query n(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)ptokens pquery /\
 output=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)pquery poutput /\
 labels=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state current))
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n(ActualRegisterLane.ActualRegisterLane.lane_store view)ptokens pentry)plabels /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view ptokens pstores pentry plabels pcache pquery poutput)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of current tokens stores entry labels cache query output).
Proof.
 intros Initialize Along E Current.
 destruct E as [initial_inputs edge_inputs states view First Prefix History
 |n old i0 s0 i1 s1 ptokens pstores pentry plabels pcache pquery poutput v0 v1 E Prefix History].
 - have[_[Inner Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control choices initial_inputs initial 0 edge_inputs states view First.
   rewrite Inner in Current. discriminate Current.
 - have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial n old i0 s0 v0 ptokens pstores pentry plabels pcache pquery poutput Initialize Along E.
   have Width:=EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow.
   have Phase:=DUTLSUReversePartialEntry.DUTLSUReversePartialEntry.previous_partial_response v0 (LoFormalExpr.LoFormalExpr.Cycle n.+1)i1 s1 v1 Width Current.
   exists n,old,i0,s0,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,v0.
   split;first exact E.
   split;first reflexivity. split;first reflexivity.
   split;first reflexivity. split;first reflexivity. split;first reflexivity.
   split;first reflexivity. split;first reflexivity. split;first reflexivity.
   split;first reflexivity.
   destruct Phase as[Mode[Backend[Partial Reset]]].
   have Link:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n old i0 s0 i1 s1 ptokens pstores pentry plabels pcache pquery poutput v0 v1 E Prefix History.
   exact(conj Mode(conj Backend(conj Partial(conj Reset Link)))).
Qed.
Print Assumptions partial_same_execution_predecessor.
End EXMemoryReportExecutionAncestorPartial.
