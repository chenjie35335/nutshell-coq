From Coq Require Import List ZArith PeanoNat.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import ActualRegisterLane.
From NutProof Require LoadAcceptedRawResponse LoadWBResponseTimestamp EXMemoryReportExecutionAncestorFacts.
Module LoadAcceptedWBAncestorMerge.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module R:=LoadAcceptedRawResponse.LoadAcceptedRawResponse.
Module Data:=LoadDataQueueContents.LoadDataQueueContents.
Definition store {choices}(p:P.point choices):=A.lane_store(P.actual choices p).

(* All metadata below is projected from the same actual execution, rather
   than supplied as a separate owner-history hypothesis. *)
Lemma execution_origin q choices initial whole p:
 PF.actual_execution q choices initial whole p ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices(P.cycle choices p)
  (P.states choices p)(P.tokens choices p)(P.stores choices p).
Proof.
 move=>Execution.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace
  q choices initial whole (P.cycle choices p)(P.previous choices p)(P.inputs choices p)
  (P.states choices p)(P.actual choices p)(P.tokens choices p)(P.stores choices p)
  (P.entry choices p)(P.labels choices p)(P.cache choices p)(P.query choices p)(P.output choices p) Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline
  q choices initial whole _ _ _ _ _ _ _ _ _ Trace.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache
  q choices _ _ _ _ _ _ _ _ _ Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue
  q choices _ _ _ _ _ _ _ Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint
  q choices _ _ _ _ _ _ Queue.
 exact(EXMemoryReportJointHistory.EXMemoryReportJointHistory.projects_same_origin
  choices _ _ _ _ _ Joint).
Qed.

Lemma link_accepted_cases q choices initial whole response next phase older inputs
 (before:V.edge_view choices phase older inputs(P.previous choices response)):
 P.link q choices initial whole response next ->
 is_zero(Store.acc 9358%num(store response))=false ->
 is_zero(Store.acc 8256%num(store response))=true \/
 Store.acc 7967%num(store response)<>from_nat 3 1 \/
 Store.acc 8025%num(store next)=
  R.accepted_result(store response)(Data.payload(V.view_state(P.actual choices response))).
Proof.
 move=>Link Accepted.
 destruct Link as[k previous i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Execution Prefix History].
 cbn[P.previous P.actual P.point_of store]in before,Accepted|-*.
 exact(R.accepted_next_wb_cases choices phase (LoFormalExpr.LoFormalExpr.Cycle k)
  (LoFormalExpr.LoFormalExpr.Cycle k.+1) older inputs previous i0 s0 i1 s1 before v0 v1 Accepted).
Qed.

(* An unmatched next-WB owner remains an actual causal branch. In the
   matched branch, ancestor uniqueness identifies the physical WB point;
   no equality of receipt data and execution data is an input. *)
Theorem accepted_wb_merge_cases q choices initial whole response next current n id phase older inputs
 (before:V.edge_view choices phase older inputs(P.previous choices response)):
 P.link q choices initial whole response next ->
 P.ancestor q choices initial whole n next current ->
 T.wb_token(P.tokens choices current)=Some id ->
 is_zero(Store.acc 9358%num(store response))=false ->
 T.wb_token(P.tokens choices next)<>Some id \/
 (n=0 /\next=current /\
  (is_zero(Store.acc 8256%num(store response))=true \/
   Store.acc 7967%num(store response)<>from_nat 3 1 \/
   Store.acc 8025%num(store current)=
    R.accepted_result(store response)(Data.payload(V.view_state(P.actual choices response))))).
Proof.
 move=>Link Path Current Accepted.
 destruct(T.wb_token(P.tokens choices next))as[owner|]eqn:Next.
 - destruct(Nat.eq_dec owner id)as[Same|Different].
   + subst owner. right.
     have History:=execution_origin q choices initial whole next
      (PF.link_right_execution q choices initial whole response next Link).
     have[Zero Equal]:=LoadWBResponseTimestamp.LoadWBResponseTimestamp.same_wb_point
      q choices initial whole n next current id Path History Next Current.
     split;first exact Zero. split;first exact Equal.
     rewrite -Equal. exact(link_accepted_cases q choices initial whole response next phase older inputs before Link Accepted).
   + left. move=>Equal. inversion Equal. contradiction.
 - left. discriminate.
Qed.
Print Assumptions accepted_wb_merge_cases.
End LoadAcceptedWBAncestorMerge.
