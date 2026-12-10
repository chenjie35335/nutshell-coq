From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchQueueTaggedFIFOActualHandshake EXMemoryReportExecutionAncestor.
Module FetchQueueTaggedFIFOHandshakeClockStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module B:=FetchQueueRegisterBindings.FetchQueueRegisterBindings.
Module Init:=FetchQueueInitialization.FetchQueueInitialization.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module Q:=FetchQueueOriginState.FetchQueueOriginState.
Module R:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Module Tagged:=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.
Theorem actual_link_order choices initial whole before after Predicate (tags:J.queue) cache:
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Q.good Predicate(P.previous choices before)(J.erase tags) ->
 exists head tail maybe valid ready reset flush,
 head<4 /\tail<4 /\
 Store.acc 47263%num(A.lane_store(P.actual choices before))=from_nat 2 head /\
 Store.acc 47261%num(A.lane_store(P.actual choices before))=from_nat 2 tail /\
 Store.acc 47259%num(A.lane_store(P.actual choices before))=[::maybe] /\
 Store.acc 46318%num(A.lane_store(P.actual choices before))=[::ready] /\
 Store.acc 46569%num(A.lane_store(P.actual choices before))=[::~~R.empty head tail maybe] /\
 Store.acc 48096%num(A.lane_store(P.actual choices before))=[::R.enqueue head tail maybe valid] /\
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::reset] /\
 Store.acc 46316%num(A.lane_store(P.actual choices before))=[::flush] /\
 Store.acc 47263%num(A.lane_store(P.actual choices after))=from_nat 2(R.pointer_next reset flush head(R.enqueue head tail maybe valid)) /\
 Store.acc 47261%num(A.lane_store(P.actual choices after))=from_nat 2(R.pointer_next reset flush tail(R.dequeue head tail maybe ready)) /\
 Store.acc 47259%num(A.lane_store(P.actual choices after))=[::R.full_next reset flush maybe(R.enqueue head tail maybe valid)(R.dequeue head tail maybe ready)] /\
 to_nat(Store.acc 47263%num(A.lane_store(P.actual choices after)))=R.pointer_next reset flush head(R.enqueue head tail maybe valid) /\
 to_nat(Store.acc 47261%num(A.lane_store(P.actual choices after)))=R.pointer_next reset flush tail(R.dequeue head tail maybe ready) /\
 Tagged.ordered(to_nat(Store.acc 47263%num(A.lane_store(P.actual choices after))))
 (to_nat(Store.acc 47261%num(A.lane_store(P.actual choices after))))
 (~~is_zero(Store.acc 47259%num(A.lane_store(P.actual choices after))))
 (J.update tags reset head(R.enqueue head tail maybe valid)(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache))=
 if reset||flush then[::]else
 (if R.dequeue head tail maybe ready then behead(Tagged.ordered head tail maybe tags)else Tagged.ordered head tail maybe tags)++
 (if R.enqueue head tail maybe valid then[::Some(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)]else[::]).
Proof.
 move=>Link Good.
 destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels credit query output v0 v1 Actual Prefix Trace].
 cbn[P.point_of P.actual P.previous P.cycle]in Good|-*.
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=
 FetchQueueTaggedFIFOActualHandshake.FetchQueueTaggedFIFOActualHandshake.actual_step_order v0 Predicate tags cache Good.
 destruct Facts as[Head[Tail[HW[TW[FW[Ready[Input[Enq[Reset[Flush[NH[NT[NF Order]]]]]]]]]]]]].
 have CH:=A.lane_current_carry v1 47263%num 2 46400%num B.head_decl_prefix B.head_decl_suffix(V.view_state v0)(V.view_root v0)B.head_decl_split B.head_decl_after Init.head_pending_frame.
 have CT:=A.lane_current_carry v1 47261%num 2 46400%num B.tail_decl_prefix B.tail_decl_suffix(V.view_state v0)(V.view_root v0)B.tail_decl_split B.tail_decl_after Init.tail_pending_frame.
 have CF:=A.lane_current_carry v1 47259%num 1 46400%num B.full_decl_prefix B.full_decl_suffix(V.view_state v0)(V.view_root v0)B.full_decl_split B.full_decl_after Init.full_pending_frame.
 have AfterHead:Store.acc 47263%num(A.lane_store v1)=from_nat 2(R.pointer_next reset flush head(R.enqueue head tail maybe valid)) by rewrite CH NH.
 have AfterTail:Store.acc 47261%num(A.lane_store v1)=from_nat 2(R.pointer_next reset flush tail(R.dequeue head tail maybe ready)) by rewrite CT NT.
 have AfterFull:Store.acc 47259%num(A.lane_store v1)=[::R.full_next reset flush maybe(R.enqueue head tail maybe valid)(R.dequeue head tail maybe ready)] by rewrite CF NF.
 have HeadBound:=Q.pointer_bound reset flush head(R.enqueue head tail maybe valid)Head.
 have TailBound:=Q.pointer_bound reset flush tail(R.dequeue head tail maybe ready)Tail.
 have HeadNat:to_nat(Store.acc 47263%num(A.lane_store v1))=R.pointer_next reset flush head(R.enqueue head tail maybe valid).
 { rewrite AfterHead. exact(@to_nat_from_nat_bounded 2 _ HeadBound). }
 have TailNat:to_nat(Store.acc 47261%num(A.lane_store v1))=R.pointer_next reset flush tail(R.dequeue head tail maybe ready).
 { rewrite AfterTail. exact(@to_nat_from_nat_bounded 2 _ TailBound). }
 exists head,tail,maybe,valid,ready,reset,flush.
 split;first exact Head. split;first exact Tail. split;first exact HW. split;first exact TW.
 split;first exact FW. split;first exact Ready. split;first exact Input. split;first exact Enq. split;first exact Reset. split;first exact Flush.
 split;first exact AfterHead. split;first exact AfterTail. split;first exact AfterFull.
 split;first exact HeadNat. split;first exact TailNat.
 rewrite HeadNat TailNat AfterFull.
 have Boolean:forall b,~~is_zero[::b]=b by destruct b;reflexivity.
 rewrite Boolean. exact Order.
Qed.
Print Assumptions actual_link_order.
End FetchQueueTaggedFIFOHandshakeClockStep.
