From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedRequestOwner EXMemoryNormalPendingOwner EXMemoryPendingPreviousIncomplete.
Module EXMemoryAcceptedOwnerTiming.
Theorem accepted_current_owner q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists e owner issue,
 entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some owner /\ stores owner=Some issue /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\ EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\ query=None /\ output=None /\
 exists n oldest sample ptokens pstores pentry plabels pcache pquery poutput,
 exists before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)oldest sample older,
 k=n.+1 /\
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n oldest sample older before ptokens pstores pentry plabels pcache pquery poutput /\
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
Proof.
 move=> Initialize Along Support E Accepted.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have CPU:=EXMemoryAcceptedRequestOwner.EXMemoryAcceptedRequestOwner.execution_accepted_cpu_credit q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output E Flow Accepted.
 have[Inner[Query[Output Flag]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)CPU.
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite Inner. reflexivity. }
 have Owned:=EXMemoryNormalPendingOwner.EXMemoryNormalPendingOwner.pending_same_ex_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E.
 destruct(Owned Busy)as[e[owner[Entry[Token[Slot WB]]]]].
 have Retained:=EXMemoryCacheRetainedOwnerExplicit.EXMemoryCacheRetainedOwnerExplicit.cache_cpu_has_retained_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 destruct CPU as[credit[At Chosen]].
 have[captured[id[issue[REntry[RToken[Recorded Rest]]]]]]:=Retained credit At Chosen.
 rewrite Entry in REntry. injection REntry as Same. subst captured.
 rewrite Token in RToken. injection RToken as Same. subst id.
 have[n[oldest[sample[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[before[Cycle[Previous Incomplete]]]]]]]]]]]]]:=EXMemoryPendingPreviousIncomplete.EXMemoryPendingPreviousIncomplete.pending_previous_incomplete q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E Busy.
 have[Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle k)oldest sample older edge_inputs states before view Accepted.
 change(is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Response.
 rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response view)(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view)in Response.
 exists e,owner,issue.
 split;first exact Entry. split;first exact Token. split;first exact Recorded.
 split;first exact Slot. split;first exact WB. split;first exact Inner.
 split;first exact Response. split;first exact Query. split;first exact Output.
 exists n,oldest,sample,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,before.
 exact(conj Cycle(conj Previous Incomplete)).
Qed.
Print Assumptions accepted_current_owner.
End EXMemoryAcceptedOwnerTiming.
