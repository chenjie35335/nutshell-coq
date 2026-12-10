From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueExecutionCooldown.
Module MemoryQueueExecutionWindow.
(* The witness is an ancestor of this very execution, including its original
   token/store maps.  Event index j denotes actual Cycle (j+1). *)
Theorem event_has_same_execution_view q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 forall j,Nat.lt j(List.length items) ->
 exists prefix suffix previous sample past ptokens pstores pentry plabels pcache pquery poutput,
 exists pv:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle j.+1)previous sample past,
 items=prefix++suffix /\
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole j.+1 previous sample past pv ptokens pstores pentry plabels pcache pquery poutput prefix /\
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at items j=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q pv.
Proof.
 move=> Events j Bound.
 have Length:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
 have Earlier:Nat.le j.+1 k by rewrite -Length;lia.
 destruct(MemoryQueueExecutionPrefix.MemoryQueueExecutionPrefix.history_ancestor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events j.+1 Earlier)as[prefix[suffix[previous[sample[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Parts Path]]]]]]]]]]]]]].
 exists prefix,suffix,previous,sample,past,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pv.
 split;first exact Parts. split;first exact Path.
 have PrefixLength:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path.
 have Inside:Nat.lt j(List.length prefix) by rewrite PrefixLength;lia.
 have AtLast:=MemoryQueueExecutionCooldown.MemoryQueueExecutionCooldown.history_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path ltac:(lia).
 unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at.
 rewrite Parts(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_prefix _ MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.padding prefix suffix j Inside).
 exact AtLast.
Qed.
Print Assumptions event_has_same_execution_view.
End MemoryQueueExecutionWindow.
