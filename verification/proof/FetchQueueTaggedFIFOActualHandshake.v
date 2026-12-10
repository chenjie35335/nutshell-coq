From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchQueueTaggedFIFO FetchRequestQueueJointHistory FetchQueueRingAlgebra FetchQueueOriginState FetchQueueControlView FetchQueueControl FetchQueueEnqueueValue FetchQueueRegisterBindings FetchQueueInitialization ActualFlatEdgeView ActualRegisterLane.
Module FetchQueueTaggedFIFOActualHandshake.
Module R:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Module Q:=FetchQueueOriginState.FetchQueueOriginState.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module Tagged:=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.
Theorem actual_step_order {choices k previous inputs states}
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states) Predicate (q:J.queue) cache:
 Q.good Predicate previous(J.erase q) ->
 exists head tail maybe valid ready reset flush,
 head<4 /\tail<4 /\
 Store.acc 47263%num(A.lane_store view)=from_nat 2 head /\
 Store.acc 47261%num(A.lane_store view)=from_nat 2 tail /\
 Store.acc 47259%num(A.lane_store view)=[::maybe] /\
 Store.acc 46318%num(A.lane_store view)=[::ready] /\
 Store.acc 46569%num(A.lane_store view)=[::~~R.empty head tail maybe] /\
 Store.acc 48096%num(A.lane_store view)=[::R.enqueue head tail maybe valid] /\
 Store.acc 46399%num(A.lane_store view)=[::reset] /\
 Store.acc 46316%num(A.lane_store view)=[::flush] /\
 Store.acc 47263%num(C.next_registers(V.view_state view))=from_nat 2(R.pointer_next reset flush head(R.enqueue head tail maybe valid)) /\
 Store.acc 47261%num(C.next_registers(V.view_state view))=from_nat 2(R.pointer_next reset flush tail(R.dequeue head tail maybe ready)) /\
 Store.acc 47259%num(C.next_registers(V.view_state view))=[::R.full_next reset flush maybe(R.enqueue head tail maybe valid)(R.dequeue head tail maybe ready)] /\
 Tagged.ordered(R.pointer_next reset flush head(R.enqueue head tail maybe valid))
 (R.pointer_next reset flush tail(R.dequeue head tail maybe ready))
 (R.full_next reset flush maybe(R.enqueue head tail maybe valid)(R.dequeue head tail maybe ready))
 (J.update q reset head(R.enqueue head tail maybe valid)(J.Entry k(A.lane_store view)cache))=
 if reset||flush then[::]else
 (if R.dequeue head tail maybe ready then behead(Tagged.ordered head tail maybe q)else Tagged.ordered head tail maybe q)++
 (if R.enqueue head tail maybe valid then[::Some(J.Entry k(A.lane_store view)cache)]else[::]).
Proof.
 move=>[root[head[tail[maybe[Root[Head[Tail[Rep Rest]]]]]]]].
 destruct Rep as[HeadNext[TailNext FullNext]].
 have CarryH:=A.lane_current_carry view 47263%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueInitialization.FetchQueueInitialization.head_pending_frame.
 have CarryT:=A.lane_current_carry view 47261%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame.
 have CarryF:=A.lane_current_carry view 47259%num 1 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueInitialization.FetchQueueInitialization.full_pending_frame.
 have HeadWord:Store.acc 47263%num(A.lane_store view)=from_nat 2 head by rewrite CarryH.
 have TailWord:Store.acc 47261%num(A.lane_store view)=from_nat 2 tail by rewrite CarryT.
 have FullWord:Store.acc 47259%num(A.lane_store view)=[::maybe] by rewrite CarryF.
 have[valid[ready[flush[reset[Frontier[Reset[NextHead[NextTail NextFull]]]]]]]]:=
 FetchQueueControlView.FetchQueueControlView.actual_next view head tail maybe Head Tail HeadWord TailWord FullWord.
 have[_ Flush]:=(proj1(List.Forall_forall _ _)Frontier)(46316%num,(Fuint 1,[::flush]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have[_ Ready]:=(proj1(List.Forall_forall _ _)Frontier)(46318%num,(Fuint 1,[::ready]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have[_ Input]:=(proj1(List.Forall_forall _ _)Frontier)(46569%num,(Fuint 1,[::~~R.empty head tail maybe]))ltac:(cbn[FetchQueueControl.FetchQueueControl.frontier List.In];tauto).
 have Enqueue:=FetchQueueEnqueueValue.FetchQueueEnqueueValue.actual_enqueue view head tail maybe valid ready flush Frontier.
 exists head,tail,maybe,valid,ready,reset,flush.
 split;first exact Head. split;first exact Tail. split;first exact HeadWord. split;first exact TailWord. split;first exact FullWord.
 split;first exact Ready. split;first exact Input. split;first exact Enqueue. split;first exact Reset. split;first exact Flush. split;first exact NextHead.
 split;first exact NextTail. split;first exact NextFull.
 exact(Tagged.fifo_step head tail maybe valid ready reset flush q(J.Entry k(A.lane_store view)cache)Head Tail).
Qed.
Print Assumptions actual_step_order.
End FetchQueueTaggedFIFOActualHandshake.
