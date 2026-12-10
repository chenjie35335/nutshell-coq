From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMFetchPhysicalTagFlow MemoryOriginalPrefixStoreUnique FetchPNPCActualUpdateHistory.
Module IMFetchPhysicalFlowUnique.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Lemma sources_equal k0 k1(store0 store1:Store.t)(cache0 cache1 relay0 relay1:T.source):
 k0=k1 ->store0=store1 ->cache0=cache1 ->relay0=relay1 ->
 T.next_cache k0 store0 cache0 relay0=T.next_cache k1 store1 cache1 relay1 /\
 T.next_relay k0 store0 relay0=T.next_relay k1 store1 relay1 /\
 J.Entry k0 store0 cache0=J.Entry k1 store1 cache1.
Proof. move=>K Store Cache Relay. subst k1 store1 cache1 relay1. repeat split;reflexivity. Qed.
Theorem same_cycle choices initial whole current cache relay q first:
 F.flow choices initial whole current cache relay q first ->
 forall current1 cache1 relay1 q1 first1,
 F.flow choices initial whole current1 cache1 relay1 q1 first1 ->
 P.cycle choices current = P.cycle choices current1 ->
 cache=cache1 /\relay=relay1 /\forall position,q position=q1 position.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after cache relay q first records head enq reset Past IH Run Link Bound Head Enq Reset Next];move=>current1 cache1 relay1 q1 first1 Other Cycle.
 - destruct Other as[reset_inputs1 inputs1 states1 view1 Init1 Eval1|before1 after1 cache1 relay1 q1 first1 records1 head1 enq1 reset1 Past1 Run1 Link1 Bound1 Head1 Enq1 Reset1 Next1].
   + split;first reflexivity. split;first reflexivity. by intros.
   + have C1:=PF.link_cycle _ _ _ _ _ _ Link1. cbn[P.cycle P.point_of]in Cycle. lia.
 - destruct Other as[reset_inputs1 inputs1 states1 view1 Init1 Eval1|before1 after1 cache1 relay1 q1 first1 records1 head1 enq1 reset1 Past1 Run1 Link1 Bound1 Head1 Enq1 Reset1 Next1].
   + have C0:=PF.link_cycle _ _ _ _ _ _ Link. cbn[P.cycle P.point_of]in Cycle. lia.
   + have C0:=PF.link_cycle _ _ _ _ _ _ Link.
     have C1:=PF.link_cycle _ _ _ _ _ _ Link1.
     have BeforeCycle:P.cycle choices before = P.cycle choices before1 by lia.
     have[Cache[Relay Queue]]:=IH before1 cache1 relay1 q1 first1 Past1 BeforeCycle.
     have Reach0:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.link_before_reached choices initial whole before after Link.
     have Reach1:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.link_before_reached choices initial whole before1 after1 Link1.
     have Aligned:E.reached choices initial whole(P.cycle choices before)(A.lane_store(P.actual choices before1)):=
     @Logic.eq_rect nat(P.cycle choices before1)(fun id=>E.reached choices initial whole id(A.lane_store(P.actual choices before1)))Reach1(P.cycle choices before)(Logic.eq_sym BeforeCycle).
     have StoreSame:=MemoryOriginalPrefixStoreUnique.MemoryOriginalPrefixStoreUnique.reached_store choices initial whole(P.cycle choices before)(A.lane_store(P.actual choices before))(A.lane_store(P.actual choices before1))Reach0 Aligned.
     have HeadSame:head=head1.
     { have Words:from_nat 2 head=from_nat 2 head1 by rewrite -Head StoreSame Head1.
       have Numbers:=f_equal to_nat Words.
       by rewrite(@to_nat_from_nat_bounded 2 head Bound)(@to_nat_from_nat_bounded 2 head1 Bound1)in Numbers. }
     have EnqSame:enq=enq1 by rewrite StoreSame Enq1 in Enq;injection Enq.
     have ResetSame:reset=reset1 by rewrite StoreSame Reset1 in Reset;injection Reset.
     have[NextCache[NextRelay EntrySame]]:=sources_equal _ _ _ _ _ _ _ _ BeforeCycle StoreSame Cache Relay.
     split;first exact NextCache.
     split;first exact NextRelay.
     move=>position. rewrite EntrySame HeadSame EnqSame ResetSame.
       unfold J.update. destruct reset1;first reflexivity.
       case:(enq1&&(position==head1));first reflexivity. exact(Queue position).
Qed.
Print Assumptions same_cycle.
End IMFetchPhysicalFlowUnique.
