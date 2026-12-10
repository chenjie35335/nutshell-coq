From Coq Require Import List ZArith Lia Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderCaptureFIFO FrontendDecoderLogicalEnqueue FrontendDecoderEnqueueSource.
Module FrontendDecoderCaptureOrder.
Module B:=FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module F:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.
Module G:=FrontendDecoderLogicalEnqueue.FrontendDecoderLogicalEnqueue.
Definition ids sources items:=map(fun x=>odflt 0 x)(B.labels sources items).
Definition upper(last:option nat)(id:nat):Prop:=match last with None=>False|Some last=>Nat.le id last end.
Definition ordered last xs:=StronglySorted Nat.lt xs /\ List.Forall(upper last)xs.
Lemma ordered_drop n last xs:ordered last xs ->ordered last(drop n xs).
Proof.
 move=>[Sorted Bound]. split.
 - clear Bound. revert xs Sorted. induction n as[|n IH];move=>xs Sorted;first by rewrite drop0.
   destruct xs as[|x xs];first constructor.
   inversion Sorted as[|a l Rest All];subst. exact(IH xs Rest).
 - clear Sorted. revert xs Bound. induction n as[|n IH];move=>xs Bound;first by rewrite drop0.
   destruct xs as[|x xs];first constructor.
   inversion Bound as[|a l Head Tail];subst. exact(IH xs Tail).
Qed.
Lemma sorted_append xs id:
 StronglySorted Nat.lt xs ->List.Forall(fun x=>Nat.lt x id)xs ->StronglySorted Nat.lt(xs++[::id]).
Proof.
 move=>Sorted. induction Sorted as[|x xs Sorted IH Greater];move=>Below;cbn.
 - constructor;constructor.
 - inversion Below as[|a l Head Tail];subst.
   constructor;first exact(IH Tail).
   apply List.Forall_app. split;first exact Greater.
   constructor;[exact Head|constructor].
Qed.
Lemma upper_remember k entry last store xs:
 F.ordered k entry last ->List.Forall(upper last)xs ->
 List.Forall(upper(F.remember store entry last))xs.
Proof.
 move=>Order Bound. unfold F.remember.
 case Event:(F.consumed store entry)=>[[id capture]|];last exact Bound.
 have[_ Before]:=F.consumed_order k store entry last id capture Order Event.
 destruct last as[old|];cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes upper]in Before,Bound|-*.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. have Below:=Bound x Member. cbn[upper]in Below|-*. lia.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. exfalso. exact(Bound x Member).
Qed.
Lemma below_consumed k entry last store id capture xs:
 F.ordered k entry last ->F.consumed store entry=Some(id,capture) ->
 List.Forall(upper last)xs ->List.Forall(fun x=>Nat.lt x id)xs.
Proof.
 move=>Order Event Bound.
 have[_ Before]:=F.consumed_order k store entry last id capture Order Event.
 destruct last as[old|];cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes upper]in Before,Bound|-*.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. have Below:=Bound x Member. cbn[upper]in Below|-*. lia.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. exfalso. exact(Bound x Member).
Qed.
Theorem actual_order choices initial whole current entry last origins items sources:
 L.flow choices initial whole current entry last origins items sources ->ordered last(ids sources items).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval].
 - split;constructor.
 - have[Front Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Past.
   have[History Order]:=F.flow_facts _ _ _ _ _ _ Front.
   have[valid[r0[r1[flush[Control Step]]]]]:=B.actual_step _ _ _ _ _ _ _ _ _ _ Past Link Eval.
   unfold ids. rewrite Step.
   case Cancel:(~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush).
   { split;constructor. }
   rewrite map_cat map_drop.
   have QuietReset:is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))=true.
   { case Reset:(is_zero(Store.acc 2%num(A.lane_store(P.actual choices before))));first reflexivity. by rewrite Reset /= in Cancel. }
   have NoFlush:flush=false.
   { destruct flush;last reflexivity. rewrite orbT in Cancel. discriminate Cancel. }
   have Dropped:=ordered_drop(if is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before)))then 0 else 1)last(ids sources items)IH.
   have[Sorted Bound]:=Dropped.
   have NewBound:=upper_remember(P.cycle choices before)entry last(A.lane_store(P.actual choices before))_ Order Bound.
   case Enqueue:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(L.D.head choices before)(L.D.tail choices before)&&valid).
   + have Facts:=L.D.pointer_facts _ _ _ _ _ _ Decoder.
     have[Head _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
     have Selected:=G.control_enqueue_selected _ _ _ _ _ _ _ _ Head Control QuietReset Enqueue.
     have[id[capture[Entry Other]]]:=FrontendDecoderEnqueueSource.FrontendDecoderEnqueueSource.selected_entry _ _ _ _ _ _ _ _ _ _ Past Selected.
     have FlushValue:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1876%num(Fuint 1)[::flush](proj1(proj2(proj2(proj2 Control)))) ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
     have Clear:is_zero(Store.acc 1876%num(A.lane_store(P.actual choices before)))=true by rewrite(proj2 FlushValue)NoFlush.
     have Consumed:=G.actual_logical_consume _ _ _ _ _ _ _ _ _ valid r0 r1 flush Past Control QuietReset Enqueue Clear.
     have Event:F.consumed(A.lane_store(P.actual choices before))entry=Some(id,capture) by rewrite Consumed Entry.
     have Greater:=below_consumed _ _ _ _ id capture _ Order Event Bound.
     have Last:F.remember(A.lane_store(P.actual choices before))entry last=Some id by rewrite /F.remember Event.
     rewrite Entry in NewBound Last.
     rewrite Entry /=. split;first exact(sorted_append _ _ Sorted Greater).
     apply List.Forall_app. split;first exact NewBound.
     constructor;last constructor. rewrite Last. exact(Nat.le_refl id).
   + cbn. rewrite cats0. exact(conj Sorted NewBound).
Qed.
Print Assumptions actual_order.
End FrontendDecoderCaptureOrder.
