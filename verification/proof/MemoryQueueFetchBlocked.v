From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceInstructionNormalization ReferenceMemoryInstructionActive MemoryQueueReferenceDequeue MemoryQueueReferenceCountStep MemoryQueueHistory EXMemoryReportQueueHistory.
Module MemoryQueueFetchBlocked.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
(* Translation blocking substitutes an ordinary NOP. It is not a delayed
   ready event: neither reference memory queue is consumed at this edge. *)
Theorem blocked_memory_invalid {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)=true ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Blocked.
 apply(ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.empty_instruction_invalid view).
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 cbn zeta in Decode.
 rewrite Blocked in Decode. rewrite Decode.
 unfold ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.empty_words.
 case:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 [left;reflexivity|right;left;reflexivity].
Qed.
Theorem blocked_reference_ready {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)q:
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)=true ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view)=false /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Blocked.
 have[Write Read]:=blocked_memory_invalid view Blocked.
 have Ready:MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { destruct q;cbn[MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid];
   [rewrite Read|rewrite Write];reflexivity. }
 split;first exact Ready.
 by rewrite(MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.output_ready view q)Ready.
Qed.
Theorem blocked_no_dequeue q choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store after)=true ->
 MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=false.
Proof.
 move=>Blocked.
 have[Ready _]:=blocked_reference_ready after q Blocked.
 exact(@MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.not_ready_no_dequeue q choices p0 p1 older i0 s0 i1 s1 before after Ready).
Qed.
Theorem blocked_label_update q choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 labels next_entry:
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store after)=true ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))next_entry labels=
 if MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then
 labels++(if MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then[::next_entry]else[::])else[::].
Proof.
 move=>Blocked.
 have NoDrain:=blocked_no_dequeue q choices p0 p1 older i0 s0 i1 s1 before after Blocked.
 unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels. by rewrite NoDrain.
Qed.
(* The blocked branch cannot count as a drain in the finite deadline argument.
   Under actual normal/reset-clear operation, old report labels remain as a
   prefix, even if another physical report is accepted at this edge. *)
Theorem blocked_normal_retains_labels q choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 labels next_entry:
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store after)=true ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true ->
 exists suffix,EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))next_entry labels=labels++suffix.
Proof.
 move=>Blocked Normal.
 rewrite(blocked_label_update q choices p0 p1 older i0 s0 i1 s1 before after labels next_entry Blocked)Normal.
 eexists. reflexivity.
Qed.
Print Assumptions blocked_memory_invalid.
Print Assumptions blocked_reference_ready.
Print Assumptions blocked_no_dequeue.
Print Assumptions blocked_label_update.
Print Assumptions blocked_normal_retains_labels.
End MemoryQueueFetchBlocked.
