From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingOwnerEpochTrap EXMemoryAcceptedCausalContext EXMemoryPendingOwnerCausalHistory EXMemoryNormalCompletionRequestAncestor EXMemoryCacheOwnerCompletion
 MemoryQueueAcceptedReportConditions MemoryQueueFirstNoEnqueue DUTMemoryReportCooldown EXMemoryReportExecutionAncestorSuccessful MemoryQueueResetReference.
Module EXMemoryAcceptedEpochContext.











Theorem accepted_receipt_owned_context_or_epoch_trap q choices inputs initial k previous edge_inputs states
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
 NutProof.EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.current_epoch_trap q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)).
Proof.
 move=>Initialize Along E Accepted Normal.
 have Backend:=NutProof.EXMemoryAcceptedCausalContext.EXMemoryAcceptedCausalContext.execution_enqueue_is_backend q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E Accepted.
 have[credit[captured[owner[issue[Cache[Entry[Token[At[Origin[Fire[Age[Chosen Rest]]]]]]]]]]]]:=
 NutProof.EXMemoryNormalCompletionRequestAncestor.EXMemoryNormalCompletionRequestAncestor.backend_point_request_origin q choices inputs initial(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)Initialize Along E Backend.
 change(entry=Some captured)in Entry.
 exists credit,captured,owner,issue. split;first exact Cache. split;first exact Entry. split;first exact Token. split;first exact At. split;first exact Origin.
 have[Owned|Trap]:=NutProof.EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.pending_owned_or_current_epoch_trap q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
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

Print Assumptions accepted_receipt_owned_context_or_epoch_trap.
End EXMemoryAcceptedEpochContext.
