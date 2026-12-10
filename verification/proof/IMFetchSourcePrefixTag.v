From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalFlowUnique IMFetchPhysicalFlowSegment SynchronizedReachedPrefixSegment.
Module IMFetchSourcePrefixTag.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Tag:=IMFetchResponseRequestTagOrder.IMFetchResponseRequestTagOrder.
Theorem actual_source choices reset_sample initial whole current records cache relay q first id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 F.flow choices initial whole current cache relay q first ->E.reached choices initial whole id source ->Nat.le id(P.cycle choices current) ->
 exists point prior_records cache0 relay0 q0 seed qend,
 S.execution choices initial whole point prior_records /\P.cycle choices point=id /\A.lane_store(P.actual choices point)=source /\
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole point current /\
 F.flow choices initial whole point cache0 relay0 q0 seed /\Tag.span choices initial whole point cache0 current cache /\
 F.flow choices initial whole current cache relay qend seed /\forall position,qend position=q position.
Proof.
 move=>Init Domain Run Current Reached Bound.
 have[point[prior_records[Past[Cycle[Segment Store]]]]]:=SynchronizedReachedPrefixSegment.SynchronizedReachedPrefixSegment.actual_reached_segment choices initial whole current records id source Run Reached Bound.
 have[cache0[relay0[q0[seed Prefix]]]]:=F.actual_prefix choices reset_sample initial whole point prior_records Init Domain Past.
 have[endcache[endrelay[qend[End Trace]]]]:=IMFetchPhysicalFlowSegment.IMFetchPhysicalFlowSegment.actual_extend choices reset_sample initial whole point current Init Domain Segment cache0 relay0 q0 seed Prefix.
 have[Cache[Relay Queue]]:=IMFetchPhysicalFlowUnique.IMFetchPhysicalFlowUnique.same_cycle choices initial whole current endcache endrelay qend seed End current cache relay q first Current Logic.eq_refl.
 rewrite Cache in Trace. rewrite Cache Relay in End.
 exists point,prior_records,cache0,relay0,q0,seed,qend.
 exact(conj Past(conj Cycle(conj Store(conj Segment(conj Prefix(conj Trace(conj End Queue))))))).
Qed.
Print Assumptions actual_source.
End IMFetchSourcePrefixTag.
