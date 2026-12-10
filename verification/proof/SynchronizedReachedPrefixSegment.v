From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFWaitingActualSegments MemoryOriginalPrefixStoreUnique DUTFrontendPipelineExecution EXMemoryPendingFlowExecution EXMemoryRequestPipelineTrace.
Module SynchronizedReachedPrefixSegment.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Theorem actual_reached_segment choices initial whole current records id source:
 S.execution choices initial whole current records ->E.reached choices initial whole id source ->Nat.le id(P.cycle choices current) ->
 exists before before_records,S.execution choices initial whole before before_records /\P.cycle choices before=id /\
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole before current /\A.lane_store(P.actual choices before)=source.
Proof.
 move=>Execution Reached Bound.
 have[before[old_records[Past[At Path]]]]:=IBFWaitingActualSegments.IBFWaitingActualSegments.actual_segment_at choices initial whole current records Execution id Bound.
 have Actual:=S.actual_execution choices initial whole before old_records Past.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Actual.
 have BeforeReached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace(V.view_state(P.actual choices before))(V.view_root(P.actual choices before)).
 have AtReached:E.reached choices initial whole id(A.lane_store(P.actual choices before)):=
 @Logic.eq_rect nat(P.cycle choices before)(fun position=>E.reached choices initial whole position(A.lane_store(P.actual choices before)))BeforeReached id At.
 have Same:=MemoryOriginalPrefixStoreUnique.MemoryOriginalPrefixStoreUnique.reached_store choices initial whole id(A.lane_store(P.actual choices before))source AtReached Reached.
 exists before,old_records. exact(conj Past(conj At(conj Path Same))).
Qed.
Print Assumptions actual_reached_segment.
End SynchronizedReachedPrefixSegment.
