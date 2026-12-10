From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueExecutionEvents.
Module MemoryQueueExecutionPrefix.
Theorem history_ancestor q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 forall m,Nat.le m k ->
 exists prefix suffix previous sample past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle m)previous sample past,
 items=prefix++suffix /\
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole m previous sample past pv ptokens pstores pentry plabels pcache pquery poutput prefix.
Proof.
 move=> Events. induction Events as[initial_inputs inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 Events IH Prefix NextHistory];move=> m Bound.
 - have Zero:m=0 by lia. subst m.
   exists[::],[::],initial,inputs,states,EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens,(fun _=>None),None,[::],None,None,None,view.
   split;first reflexivity.
   exact(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_first q choices initial whole initial_inputs inputs states view First Prefix FirstHistory).
 - destruct(Nat.eq_dec m k.+1)as[Equal|Different].
   + subst m.
     exists(items++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v1]),[::],s0,i1,s1,
     (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens),
     (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores),
     (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry),
     (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels),
     (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache),
     (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query),
     (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output),v1.
     split;first by rewrite cats0.
     exact(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_next q choices initial whole k older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 Events Prefix NextHistory).
   + have Earlier:Nat.le m k by lia.
     destruct(IH m Earlier)as[prefix[suffix[previous[sample[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Parts Path]]]]]]]]]]]]]].
     exists prefix,(suffix++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v1]),previous,sample,past,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pv.
     split;last exact Path. by rewrite Parts -catA.
Qed.
Print Assumptions history_ancestor.
End MemoryQueueExecutionPrefix.
