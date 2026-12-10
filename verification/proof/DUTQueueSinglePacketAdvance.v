From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require QueueSinglePacketFIFO DUTQueuePointerCanonicalStep DUTQueueHeadActual DUTFrontendSecondLaneDisabled DUTQueuePacketOriginHistory QueuePacketSelectionWritten DUTQueuePointerCarry DUTQueueOriginWrittenHistory.
Module DUTQueueSinglePacketAdvance.
Module F:=QueueSinglePacketFIFO.QueueSinglePacketFIFO.
Module H:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module W:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Q:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.
Lemma selection te store head position valid enqueue reset:
 head<4 ->position<4 ->TE.vtyp 3223%num te=Fuint 2 ->
 Store.acc 3223%num store=from_nat 2 head ->
 is_zero(Store.acc 2%num store)= ~~reset ->
 Store.acc 2225%num store=[::enqueue] ->Store.acc 3002%num store=[::valid] ->
 Store.acc 2450%num store=[::false] ->Store.acc 3334%num store=[::valid] ->
 W.select position te store=
 if reset then W.Zero else if enqueue&&valid&&(position==head)then W.Input0 else W.Keep.
Proof.
 move=>Head Position Typ Index Reset Enqueue First Second Arb.
 have Test:=QueuePacketSelectionWritten.QueuePacketSelectionWritten.test_word te store 3223%num position head Position Head Typ Index.
 unfold W.select. rewrite Reset Enqueue First Second Arb Test.
 destruct reset,enqueue,valid,(position==head);reflexivity.
Qed.
Theorem control_slot k te store origins head tail valid r0 r1 flush position:
 head<4 ->position<4 ->
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view te store head tail valid false r0 r1 flush ->
 H.advance k te store origins position=
 F.update H.Cleared(~~is_zero(Store.acc 2%num store))head(Q.allow head tail&&valid)
  (H.InputPacket k false store)origins position.
Proof.
 move=>Head Position[Input[Enqueue[Heads Rest]]].
 have Index:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 3223%num(Fuint 2)(from_nat 2 head)Heads ltac:(cbn[DUTQueueHeadControl.DUTQueueHeadControl.targets List.In];tauto).
 have Gate:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2225%num(Fuint 1)[::Q.allow head tail&&(valid||false)]Enqueue ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have First:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 3002%num(Fuint 1)[::0<DUTQueueEnqueueControl.DUTQueueEnqueueControl.amount valid false]Enqueue ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Second:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2450%num(Fuint 1)[::1<DUTQueueEnqueueControl.DUTQueueEnqueueControl.amount valid false]Enqueue ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Arb:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 3334%num(Fuint 1)[::valid]Enqueue ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have FirstValue:Store.acc 3002%num store=[::valid].
 { rewrite(proj2 First). by destruct valid. }
 have SecondValue:Store.acc 2450%num store=[::false].
 { rewrite(proj2 Second). by destruct valid. }
 have Which:=selection te store head position valid(Q.allow head tail&&(valid||false))(~~is_zero(Store.acc 2%num store))Head Position(proj1 Index)(proj2 Index)ltac:(by rewrite negbK)(proj2 Gate)FirstValue SecondValue(proj2 Arb).
 unfold H.advance,F.update. rewrite Which.
 destruct(is_zero(Store.acc 2%num store)),(Q.allow head tail),valid,(position==head);reflexivity.
Qed.
(* All fields here are recovered from real canonical queue control.  The
   payload update is exact, including inactive physical cells on flush. *)
Theorem actual_slot k choices phase previous inputs states origins
 (view:V.edge_view choices phase previous inputs states)
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(A.lane_store view)):
 exists valid r0 r1 flush,
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(V.view_types view)(A.lane_store view)
  (to_nat(Store.acc 314%num(A.lane_store view)))(to_nat(Store.acc 312%num(A.lane_store view)))valid false r0 r1 flush /\
 forall position,position<4 ->
 H.advance k(V.view_types view)(A.lane_store view)origins position=
 F.update H.Cleared(~~is_zero(Store.acc 2%num(A.lane_store view)))
  (to_nat(Store.acc 314%num(A.lane_store view)))
  (Q.allow(to_nat(Store.acc 314%num(A.lane_store view)))(to_nat(Store.acc 312%num(A.lane_store view)))&&valid)
  (H.InputPacket k false(A.lane_store view))origins position.
Proof.
 have[v0[v1[r0[r1[flush Controls]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_control choices phase previous inputs states view facts.
 have Second:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2221%num(Fuint 1)[::v1](proj1 Controls)ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 have Off:=DUTFrontendSecondLaneDisabled.DUTFrontendSecondLaneDisabled.actual_output_valid_false view.
 rewrite(proj2 Second)in Off. have V1:v1=false by injection Off. subst v1.
 exists v0,r0,r1,flush. split;first exact Controls.
 move=>position Position.
 exact(control_slot k(V.view_types view)(A.lane_store view)origins
 (to_nat(Store.acc 314%num(A.lane_store view)))(to_nat(Store.acc 312%num(A.lane_store view)))
 v0 r0 r1 flush position(proj1(DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ facts))Position Controls).
Qed.
Lemma enqueue_single head tail valid:
 QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue head tail valid false=
 if Q.allow head tail&&valid then 1 else 0.
Proof.
 unfold QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue.
 destruct valid,(Q.allow head tail);reflexivity.
Qed.
Theorem actual_contents k choices p0 p1 older i0 s0 i1 s1 origins
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(A.lane_store before)):
 let head:=to_nat(Store.acc 314%num(A.lane_store before))in
 let tail:=to_nat(Store.acc 312%num(A.lane_store before))in
 let reset:= ~~is_zero(Store.acc 2%num(A.lane_store before))in
 exists valid r0 r1 flush,
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(V.view_types before)(A.lane_store before)head tail valid false r0 r1 flush /\
 F.contents(to_nat(Store.acc 314%num(A.lane_store after)))(to_nat(Store.acc 312%num(A.lane_store after)))
 (H.advance k(V.view_types before)(A.lane_store before)origins)=
 if reset||flush then[::]else
 drop(QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue head tail r0 r1)(F.contents head tail origins)++
 (if Q.allow head tail&&valid then[::H.InputPacket k false(A.lane_store before)]else[::]).
Proof.
 cbn zeta.
 have[HB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ facts.
 have[TB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ facts.
 have[v0[v1[r0[r1[flush[Controls[Valid[NextHead NextTail]]]]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_step choices p0 older i0 s0 before facts.
 have Second:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2221%num(Fuint 1)[::v1](proj1 Controls)ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 have Off:=DUTFrontendSecondLaneDisabled.DUTFrontendSecondLaneDisabled.actual_output_valid_false before.
 rewrite(proj2 Second)in Off. have V1:v1=false by injection Off. subst v1.
 rewrite enqueue_single in Valid,NextHead.
 have[CarryHead CarryTail]:=DUTQueuePointerCarry.DUTQueuePointerCarry.actual_carry choices p0 p1 older i0 s0 i1 s1 before after.
 rewrite NextHead in CarryHead. rewrite NextTail in CarryTail.
 have HeadAfter:to_nat(Store.acc 314%num(A.lane_store after))=
 Q.pointer_next(~~is_zero(Store.acc 2%num(A.lane_store before)))flush
 (to_nat(Store.acc 314%num(A.lane_store before)))
 (if Q.allow(to_nat(Store.acc 314%num(A.lane_store before)))(to_nat(Store.acc 312%num(A.lane_store before)))&&v0 then 1 else 0).
 { rewrite CarryHead. apply(@to_nat_from_nat_bounded 2).
   exact(DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.pointer_bound _ _ _ _). }
 have TailAfter:to_nat(Store.acc 312%num(A.lane_store after))=
 Q.pointer_next(~~is_zero(Store.acc 2%num(A.lane_store before)))flush
 (to_nat(Store.acc 312%num(A.lane_store before)))
 (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue(to_nat(Store.acc 314%num(A.lane_store before)))(to_nat(Store.acc 312%num(A.lane_store before)))r0 r1).
 { rewrite CarryTail. apply(@to_nat_from_nat_bounded 2).
   exact(DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.pointer_bound _ _ _ _). }
 exists v0,r0,r1,flush. split;first exact Controls.
 rewrite(F.contents_ext _ _ _ _ (fun position Position=>control_slot k(V.view_types before)(A.lane_store before)origins _ _ v0 r0 r1 flush position HB Position Controls)).
 rewrite HeadAfter TailAfter.
 exact(F.step_contents _ _ _ _ _ _ _ _ _ HB TB Valid).
Qed.
Print Assumptions actual_contents.
Print Assumptions actual_slot.
End DUTQueueSinglePacketAdvance.
