From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingOwnerCausalHistory EXMemoryNormalCompletionRequestAncestor EXMemoryCacheOwnerCompletion
 MemoryQueueAcceptedReportConditions MemoryQueueFirstNoEnqueue DUTMemoryReportCooldown EXMemoryReportExecutionAncestorSuccessful MemoryQueueResetReference.
Module EXMemoryAcceptedCausalContext.










Lemma execution_enqueue_is_backend q choices initial whole k previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)tokens stores entry labels cache query output:
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k previous inputs states view tokens stores entry labels cache query output ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->is_zero(Store.acc 1068%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>E Accepted. destruct E as[first_initial first_inputs first_states first_view First Prefix FirstHistory|
 c old0 sample0 state0 sample1 state1 tok0 map0 ent0 lab0 cache0 query0 out0 v0 v1 Prior NextPrefix NextHistory].
 - have Zero:=MemoryQueueFirstNoEnqueue.MemoryQueueFirstNoEnqueue.first_enqueue_false q choices first_initial initial(LoFormalExpr.LoFormalExpr.Cycle 0)first_inputs first_states first_view First.
   change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store first_view))=true)in Accepted.
   rewrite Zero in Accepted. discriminate Accepted.
 - have Active:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=false.
   { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero. exact Accepted. }
   have[Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices
   (LoFormalExpr.LoFormalExpr.Cycle c)(LoFormalExpr.LoFormalExpr.Cycle c.+1)old0 sample0 state0 sample1 state1 v0 v1 Active.
   rewrite(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_same_backend v1)in Response. exact Response.
Qed.
Theorem accepted_receipt_owned_context_or_actual_trap q choices inputs initial k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 exists credit captured owner issue,
 cache=Some credit /\entry=Some captured /\NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\stores owner=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit captured /\
 ((NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None /\
 Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) \/
 NutProof.EXMemoryPendingOwnerCausalHistory.EXMemoryPendingOwnerCausalHistory.actual_trap_ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)).
Proof.
 move=>Initialize Along E Accepted Normal.
 have Backend:=execution_enqueue_is_backend q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E Accepted.
 have[credit[captured[owner[issue[Cache[Entry[Token[At[Origin[Fire[Age[Chosen Rest]]]]]]]]]]]]:=
 NutProof.EXMemoryNormalCompletionRequestAncestor.EXMemoryNormalCompletionRequestAncestor.backend_point_request_origin q choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)Initialize Along E Backend.
 change(entry=Some captured)in Entry.
 exists credit,captured,owner,issue. split;first exact Cache. split;first exact Entry. split;first exact Token. split;first exact At. split;first exact Origin.
 have[Owned|Trap]:=NutProof.EXMemoryPendingOwnerCausalHistory.EXMemoryPendingOwnerCausalHistory.pending_owned_or_actual_trap q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 - have[Flow Window]:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
   have CPU:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
   { exists credit. exact(conj Cache Chosen). }
   have[Mode RestFlow]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)CPU.
   have Busy:is_zero(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Mode.
   have[e[id[SameEntry[SameToken[EX WB]]]]]:=Owned Busy.
   rewrite Entry in SameEntry. injection SameEntry as Same. subst e.
   rewrite Token in SameToken. injection SameToken as Same. subst id.
   have Live:EXMemoryCacheOwnerCompletion.EXMemoryCacheOwnerCompletion.live_owner tokens entry.
   { exists captured,owner. exact(conj Entry(conj Token(conj EX WB))). }
   have NoTrap:=EXMemoryCacheOwnerCompletion.EXMemoryCacheOwnerCompletion.backend_live_owner_no_trap
   q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Live Backend.
   have Reset:is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset view q). exact Normal. }
   have RawReset:is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite -(EXMemoryReportExecutionAncestorSuccessful.EXMemoryReportExecutionAncestorSuccessful.same_execution_reset_alias
     q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E). exact Reset. }
   left. exact(conj EX(conj WB(conj Mode(conj NoTrap(conj Reset RawReset))))).
 - right;exact Trap.
Qed.
Print Assumptions execution_enqueue_is_backend.
Print Assumptions accepted_receipt_owned_context_or_actual_trap.
End EXMemoryAcceptedCausalContext.
