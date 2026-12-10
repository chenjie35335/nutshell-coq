From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueExecutionPrefix MemoryQueueEventCapacity DUTMemoryReportCooldownPrefix EXMemoryReportQueueCooldown.
Module MemoryQueueExecutionCooldown.
Lemma enqueue_prefix xs ys j:Nat.lt j(List.length xs) ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at(xs++ys)j=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at xs j.
Proof.
 move=> Bound. unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at.
 by rewrite(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_prefix _ MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.padding xs ys j Bound).
Qed.
Lemma enqueue_last xs event:
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at(xs++[::event])(List.length xs)=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue event.
Proof.
 unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at.
 by rewrite MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_boundary.
Qed.
Lemma snapshot_active q choices phase previous inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q view)=true ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 unfold MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot. cbn[MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue].
 move/andP=>[_ Raw]. exact(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero _ Raw).
Qed.
Lemma snapshot_quiet q choices phase previous inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=false ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q view)=false.
Proof.
 move=> Quiet. unfold MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot. cbn[MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue]. by rewrite Quiet andbF.
Qed.
Lemma history_last q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->Nat.lt 0 k ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at items(Nat.pred k)=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q view.
Proof.
 move=> Events Positive. destruct Events as[initial_inputs inputs states view First Prefix FirstHistory
 |n old i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 Events Prefix NextHistory].
 - lia.
 - have Length:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
   cbn[Nat.pred].
   have Last:=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_boundary _ MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.padding items(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v1).
   rewrite Length in Last. exact Last.
Qed.
Lemma last_cooldown q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 forall t,Nat.lt t(Nat.pred k) ->Nat.le(Nat.pred k)(Nat.add t 3) ->MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at items t=true ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q view)=false.
Proof.
 move=> Events t Lower Upper Active.
 destruct Events as[initial_inputs inputs states view First Prefix FirstHistory
 |n3 old3 i3 s3 i4 s4 tok3 map3 ent3 lab3 cache3 query3 out3 xs3 v3 v4 H3 Prefix4 Trace4].
 - cbn in Lower. lia.
 - cbn[Nat.pred]in Lower,Upper.
   destruct H3 as[initial_inputs inputs states view First Prefix FirstHistory
   |n2 old2 i2 s2 j3 t3 tok2 map2 ent2 lab2 cache2 query2 out2 xs2 v2 u3 H2 Prefix3 Trace3].
   + cbn in Lower. lia.
   + destruct(Nat.eq_dec t n2)as[Equal|Different].
     * subst t. have Length:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H2.
       have Bound:Nat.lt n2(List.length(xs2++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u3])).
       { rewrite List.app_length /= Length. lia. }
       rewrite(enqueue_prefix(xs2++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u3])[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v4]n2 Bound)in Active.
       have Last:=enqueue_last xs2(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u3).
       rewrite Length in Last. rewrite Last in Active.
       have Accepted:=snapshot_active q _ _ _ _ _ u3 Active.
       have Quiet:=DUTMemoryReportCooldownPrefix.DUTMemoryReportCooldownPrefix.accepted_next_no_enqueue q q choices _ _ _ _ _ _ _ _ _ _ v2 u3 v4 Accepted.
       exact(snapshot_quiet q _ _ _ _ _ v4 Quiet).
     * have Lower2:Nat.lt t n2 by lia.
       destruct H2 as[initial_inputs inputs states view First Prefix FirstHistory
       |n1 old1 i1 s1 j2 t2 tok1 map1 ent1 lab1 cache1 query1 out1 xs1 v1 u2 H1 Prefix2 Trace2].
       -- cbn in Lower2. lia.
       -- destruct(Nat.eq_dec t n1)as[Equal|Different1].
          ++ subst t. have Length:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1.
             have Bound:Nat.lt n1(List.length(xs1++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2])).
             { rewrite List.app_length /= Length. lia. }
             rewrite -catA in Active.
             rewrite(enqueue_prefix(xs1++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2])([::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u3]++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v4])n1 Bound)in Active.
             have Last:=enqueue_last xs1(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2).
       rewrite Length in Last. rewrite Last in Active.
             have Accepted:=snapshot_active q _ _ _ _ _ u2 Active.
             have Quiet:=DUTMemoryReportCooldownPrefix.DUTMemoryReportCooldownPrefix.accepted_two_no_enqueue q q choices _ _ _ _ _ _ _ _ _ _ _ _ _ v1 u2 u3 v4 Accepted.
             exact(snapshot_quiet q _ _ _ _ _ v4(proj2 Quiet)).
          ++ have Lower1:Nat.lt t n1 by lia.
             destruct H1 as[initial_inputs inputs states view First Prefix FirstHistory
             |n0 old0 i0 s0 j1 t1 tok0 map0 ent0 lab0 cache0 query0 out0 xs0 v0 u1 H0 Prefix1 Trace1].
             ** cbn in Lower1. lia.
             ** have Equal:t=n0 by lia. subst t.
                have Length:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0.
                have Bound:Nat.lt n0(List.length(xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])).
                { rewrite List.app_length /= Length. lia. }
                rewrite -catA -catA in Active.
                rewrite(enqueue_prefix(xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])([::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2]++([::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u3]++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v4]))n0 Bound)in Active.
                have Last:=enqueue_last xs0(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1).
       rewrite Length in Last. rewrite Last in Active.
                have Accepted:=snapshot_active q _ _ _ _ _ u1 Active.
                have Quiet:=EXMemoryReportQueueCooldown.EXMemoryReportQueueCooldown.accepted_quiet_window q q choices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 u1 u2 u3 v4 Accepted.
                exact(snapshot_quiet q _ _ _ _ _ v4(proj2(proj2 Quiet))).
Qed.
Theorem history_cooldown q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 MemoryQueueEventCapacity.MemoryQueueEventCapacity.cooldown items.
Proof.
 move=> Events t j TBound JBound Active Lower Upper.
 have Length:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
 have Before:Nat.le j.+1 k by rewrite -Length;lia.
 destruct(MemoryQueueExecutionPrefix.MemoryQueueExecutionPrefix.history_ancestor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events j.+1 Before)as[prefix[suffix[previous[sample[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Parts Path]]]]]]]]]]]]]].
 have PrefixLength:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path.
 have InPrefix:Nat.lt t(List.length prefix) by rewrite PrefixLength;lia.
 rewrite Parts (enqueue_prefix prefix suffix t InPrefix)in Active.
 have Quiet:=last_cooldown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path t ltac:(cbn;exact Lower)ltac:(cbn;exact Upper)Active.
 have AtLast:=history_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path ltac:(lia).
 have JInside:Nat.lt j(List.length prefix) by rewrite PrefixLength;lia.
 rewrite Parts (enqueue_prefix prefix suffix j JInside).
 unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at. cbn[Nat.pred]in AtLast. rewrite AtLast. exact Quiet.
Qed.
Print Assumptions history_cooldown.
End MemoryQueueExecutionCooldown.
