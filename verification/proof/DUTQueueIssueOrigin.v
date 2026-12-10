From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTQueueOriginWrittenHistory DUTQueueIssueNonempty QueueRingTailActive DUTQueuePacketOriginWitness.
Module DUTQueueIssueOrigin.
Theorem issue_has_input_capture choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists id second source_store,
 origins (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second source_store /\
 id < k /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second source_store.
Proof.
 move=> History Issue.
 have [state [Root [Pointers Invariant]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written _ _ _ _ History.
 have Equal : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. inversion Root. reflexivity. }
 subst state.
 change (DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store view)) in Pointers.
 change (DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.invariant (ActualRegisterLane.ActualRegisterLane.lane_store view) origins) in Invariant.
 have [HeadBound _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Pointers.
 have [TailBound _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Pointers.
 have Distinct:=DUTQueueIssueNonempty.DUTQueueIssueNonempty.issue_distinct_pointers view Pointers Issue.
 have Active:=QueueRingTailActive.QueueRingTailActive.distinct_tail_active _ _ HeadBound TailBound Distinct.
 have Written:=Invariant _ TailBound Active.
 destruct (origins (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))) as [|id second source_store] eqn:Source.
 - discriminate Written.
 - have [Earlier Capture]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture
 choices k states origins History _ id second source_store TailBound Source.
 exists id,second,source_store. split; first reflexivity. exact (conj Earlier Capture).
Qed.
Print Assumptions issue_has_input_capture.
End DUTQueueIssueOrigin.
