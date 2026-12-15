From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchQueueTaggedFIFOActualHandshake EXMemoryReportExecutionAncestor.
Module FetchQueueTaggedFIFOHandshakeClockStep.










Theorem actual_link_order choices initial whole before after Predicate (tags:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue) cache:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 FetchQueueOriginState.FetchQueueOriginState.good Predicate(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.erase tags) ->
 exists head tail maybe valid ready reset flush,
 head<4 /\tail<4 /\
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 head /\
 Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 tail /\
 Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::maybe] /\
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::ready] /\
 Store.acc 46569%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::~~FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty head tail maybe] /\
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid] /\
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::reset] /\
 Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::flush] /\
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)) /\
 Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)) /\
 Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)] /\
 to_nat(Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid) /\
 to_nat(Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready) /\
 FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered(to_nat(Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))
 (to_nat(Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))
 (~~is_zero(Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))
 (FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update tags reset head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache))=
 if reset||flush then[::]else
 (if FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready then behead(FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head tail maybe tags)else FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head tail maybe tags)++
 (if FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid then[::Some(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache)]else[::]).
Proof.
 move=>Link Good.
 destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels credit query output v0 v1 Actual Prefix Trace].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle]in Good|-*.
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=
 FetchQueueTaggedFIFOActualHandshake.FetchQueueTaggedFIFOActualHandshake.actual_step_order v0 Predicate tags cache Good.
 destruct Facts as[Head[Tail[HW[TW[FW[Ready[Input[Enq[Reset[Flush[NH[NT[NF Order]]]]]]]]]]]]].
 have CH:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 47263%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueInitialization.FetchQueueInitialization.head_pending_frame.
 have CT:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 47261%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame.
 have CF:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 47259%num 1 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueInitialization.FetchQueueInitialization.full_pending_frame.
 have AfterHead:Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)) by rewrite CH NH.
 have AfterTail:Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=from_nat 2(FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)) by rewrite CT NT.
 have AfterFull:Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)] by rewrite CF NF.
 have HeadBound:=FetchQueueOriginState.FetchQueueOriginState.pointer_bound reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid)Head.
 have TailBound:=FetchQueueOriginState.FetchQueueOriginState.pointer_bound reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready)Tail.
 have HeadNat:to_nat(Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid).
 { rewrite AfterHead. exact(@to_nat_from_nat_bounded 2 _ HeadBound). }
 have TailNat:to_nat(Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready).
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
