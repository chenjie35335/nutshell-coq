From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchResponseEpochSource IMFetchPhysicalFlowUnique.
Module IMFetchActualEpochTag.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Theorem actual_source choices reset_sample initial whole current records cache relay q first old_id request source successor source_records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->F.flow choices initial whole current cache relay q first ->
 cache=Some(old_id,request) ->S.execution choices initial whole source source_records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole source successor ->
 Nat.lt old_id(P.cycle choices source) ->Nat.le(P.cycle choices source)(P.cycle choices current) ->
 exists source_relay source_q seed,
 F.flow choices initial whole source(Some(old_id,request))source_relay source_q seed /\
 Store.acc 46394%num(A.lane_store(P.actual choices source))=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(Some(old_id,request))) /\
 Store.acc 46392%num(A.lane_store(P.actual choices source))=FetchRequestNextPC.FetchRequestNextPC.next_pc(T.value(Some(old_id,request))).
Proof.
 move=>Init Domain Run Flow At SourceRun Link Earlier Bound.
 have Reached:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.link_before_reached choices initial whole source successor Link.
 have Epoch:=IMFetchResponseEpochSource.IMFetchResponseEpochSource.actual_epoch_source choices reset_sample initial whole current records cache relay q first old_id request(P.cycle choices source)(A.lane_store(P.actual choices source))Init Domain Run Flow At Reached Earlier Bound.
 destruct Epoch as[point[prior_records[relay0[q0[seed0 Facts]]]]].
 destruct Facts as[Past[Cycle[Store[Prefix[Trace[PC NPC]]]]]].
 have[source_cache[source_relay[source_q[seed SourceFlow]]]]:=F.actual_prefix choices reset_sample initial whole source source_records Init Domain SourceRun.
 have[Cache[Relay Queue]]:=IMFetchPhysicalFlowUnique.IMFetchPhysicalFlowUnique.same_cycle choices initial whole point(Some(old_id,request))relay0 q0 seed0 Prefix source source_cache source_relay source_q seed SourceFlow Cycle.
 rewrite -Cache in SourceFlow.
 exists source_relay,source_q,seed. exact(conj SourceFlow(conj PC NPC)).
Qed.
Print Assumptions actual_source.
End IMFetchActualEpochTag.
