From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchQueueRingAlgebra FetchQueueOriginState FetchQueueControlView FetchQueueControl FetchQueueEnqueueValue FetchQueueRegisterBindings FetchQueueInitialization ActualFlatEdgeView ActualRegisterLane.
Module FetchQueueFIFOOrder.





Definition positions head tail maybe:=map(fun offset=>Nat.modulo(tail+offset)4)(iota 0(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.count head tail maybe)).
Definition ordered head tail maybe(source:NutProof.FetchQueueOriginState.FetchQueueOriginState.origins):=map source(positions head tail maybe).
(* Enumerate the sixteen pointer states and actual Boolean fire controls.
   The payload function remains arbitrary: this is FIFO order, not a PC-value
   equality hypothesis. Flush empties the active list even though stale
   physical source entries intentionally remain in Q.update. *)
Lemma fifo_step head tail maybe valid ready reset flush source capture:
 head<4 ->tail<4 ->
 let enq:=NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid in
 let deq:=NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready in
 ordered(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head enq)(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail deq)
 (NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe enq deq)(NutProof.FetchQueueOriginState.FetchQueueOriginState.update source reset head enq capture)=
 if reset||flush then[::]else
 (if deq then behead(ordered head tail maybe source)else ordered head tail maybe source)++
 (if enq then[::Some capture]else[::]).
Proof.
 move=>Head Tail.
 destruct head as[|[|[|[|head]]]];try discriminate Head;
 destruct tail as[|[|[|[|tail]]]];try discriminate Tail;
 destruct maybe,valid,ready,reset,flush;reflexivity.
Qed.
Theorem actual_step_order {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) Predicate source:
 NutProof.FetchQueueOriginState.FetchQueueOriginState.good Predicate previous source ->
 exists head tail maybe valid ready reset flush,
 head<4 /\tail<4 /\
 Store.acc 47263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head /\
 Store.acc 47261%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 tail /\
 Store.acc 48096%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid] /\
 Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
 Store.acc 46316%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flush] /\
 Store.acc 47263%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)) /\
 Store.acc 47261%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)) /\
 Store.acc 47259%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)] /\
 ordered(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid))
 (NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready))
 (NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready))
 (NutProof.FetchQueueOriginState.FetchQueueOriginState.update source reset head(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 if reset||flush then[::]else
 (if NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready then behead(ordered head tail maybe source)else ordered head tail maybe source)++
 (if NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid then[::Some(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)]else[::]).
Proof.
 move=>[root[head[tail[maybe[Root[Head[Tail[Rep Rest]]]]]]]].
 destruct Rep as[HeadNext[TailNext FullNext]].
 have CarryH:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47263%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueInitialization.FetchQueueInitialization.head_pending_frame.
 have CarryT:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47261%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame.
 have CarryF:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47259%num 1 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueInitialization.FetchQueueInitialization.full_pending_frame.
 have HeadWord:Store.acc 47263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head by rewrite CarryH.
 have TailWord:Store.acc 47261%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 tail by rewrite CarryT.
 have FullWord:Store.acc 47259%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::maybe] by rewrite CarryF.
 have[valid[ready[flush[reset[Frontier[Reset[NextHead[NextTail NextFull]]]]]]]]:=
 FetchQueueControlView.FetchQueueControlView.actual_next view head tail maybe Head Tail HeadWord TailWord FullWord.
 have[_ Flush]:=(proj1(List.Forall_forall _ _)Frontier)(46316%num,(Fuint 1,[::flush]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have Enqueue:=FetchQueueEnqueueValue.FetchQueueEnqueueValue.actual_enqueue view head tail maybe valid ready flush Frontier.
 exists head,tail,maybe,valid,ready,reset,flush.
 split;first exact Head. split;first exact Tail. split;first exact HeadWord. split;first exact TailWord.
 split;first exact Enqueue. split;first exact Reset. split;first exact Flush. split;first exact NextHead.
 split;first exact NextTail. split;first exact NextFull.
 exact(fifo_step head tail maybe valid ready reset flush source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Head Tail).
Qed.
Print Assumptions fifo_step.
Print Assumptions actual_step_order.
End FetchQueueFIFOOrder.
