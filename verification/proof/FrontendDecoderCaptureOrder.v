From Coq Require Import List ZArith Lia Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require SortedNatAppend FrontendDecoderCaptureFIFO FrontendDecoderLogicalEnqueue FrontendDecoderEnqueueSource.
Module FrontendDecoderCaptureOrder.







Definition ids sources items:=map(fun x=>odflt 0 x)(NutProof.FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.labels sources items).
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
Proof. exact(SortedNatAppend.SortedNatAppend.sorted_append xs id). Qed.
Lemma upper_remember k entry last store xs:
 NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.ordered k entry last ->List.Forall(upper last)xs ->
 List.Forall(upper(NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember store entry last))xs.
Proof.
 move=>Order Bound. unfold NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember.
 case Event:(NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed store entry)=>[[id capture]|];last exact Bound.
 have[_ Before]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed_order k store entry last id capture Order Event.
 destruct last as[old|];cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes upper]in Before,Bound|-*.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. have Below:=Bound x Member. cbn[upper]in Below|-*. lia.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. exfalso. exact(Bound x Member).
Qed.
Lemma below_consumed k entry last store id capture xs:
 NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.ordered k entry last ->NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed store entry=Some(id,capture) ->
 List.Forall(upper last)xs ->List.Forall(fun x=>Nat.lt x id)xs.
Proof.
 move=>Order Event Bound.
 have[_ Before]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed_order k store entry last id capture Order Event.
 destruct last as[old|];cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes upper]in Before,Bound|-*.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. have Below:=Bound x Member. cbn[upper]in Below|-*. lia.
 - move/List.Forall_forall:Bound=>Bound. apply/List.Forall_forall. move=>x Member. exfalso. exact(Bound x Member).
Qed.
Theorem actual_order choices initial whole current entry last origins items sources:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->ordered last(ids sources items).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval].
 - split;constructor.
 - have[Front Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Past.
   have[History Order]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
   have[valid[r0[r1[flush[Control Step]]]]]:=NutProof.FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.actual_step _ _ _ _ _ _ _ _ _ _ Past Link Eval.
   unfold ids. rewrite Step.
   case Cancel:(~~is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush).
   { split;constructor. }
   rewrite map_cat map_drop.
   have QuietReset:is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
   { case Reset:(is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first reflexivity. by rewrite Reset /= in Cancel. }
   have NoFlush:flush=false.
   { destruct flush;last reflexivity. rewrite orbT in Cancel. discriminate Cancel. }
   have Dropped:=ordered_drop(if is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))then 0 else 1)last(ids sources items)IH.
   have[Sorted Bound]:=Dropped.
   have NewBound:=upper_remember(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry last(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))_ Order Bound.
   case Enqueue:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid).
   + have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder.
     have[Head _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
     have Selected:=NutProof.FrontendDecoderLogicalEnqueue.FrontendDecoderLogicalEnqueue.control_enqueue_selected _ _ _ _ _ _ _ _ Head Control QuietReset Enqueue.
     have[id[capture[Entry Other]]]:=FrontendDecoderEnqueueSource.FrontendDecoderEnqueueSource.selected_entry _ _ _ _ _ _ _ _ _ _ Past Selected.
     have FlushValue:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1876%num(Fuint 1)[::flush](proj1(proj2(proj2(proj2 Control)))) ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
     have Clear:is_zero(Store.acc 1876%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true by rewrite(proj2 FlushValue)NoFlush.
     have Consumed:=NutProof.FrontendDecoderLogicalEnqueue.FrontendDecoderLogicalEnqueue.actual_logical_consume _ _ _ _ _ _ _ _ _ valid r0 r1 flush Past Control QuietReset Enqueue Clear.
     have Event:NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry=Some(id,capture) by rewrite Consumed Entry.
     have Greater:=below_consumed _ _ _ _ id capture _ Order Event Bound.
     have Last:NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last=Some id by rewrite /NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember Event.
     rewrite Entry in NewBound Last.
     rewrite Entry /=. split;first exact(sorted_append _ _ Sorted Greater).
     apply List.Forall_app. split;first exact NewBound.
     constructor;last constructor. rewrite Last. exact(Nat.le_refl id).
   + cbn. rewrite cats0. exact(conj Sorted NewBound).
Qed.
Print Assumptions sorted_append.
Print Assumptions actual_order.
End FrontendDecoderCaptureOrder.
