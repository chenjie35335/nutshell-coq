From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTQueueSlot0Branch DUTAddIssueCapture DUTIssueInstructionContract.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module Q:=DUTQueueSlot0Branch.QueueSlot0Branch.
Module I:=DUTIssueInstructionContract.DUTIssueInstructionContract.
Theorem queue_add_controls_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 Q.port0_add_event (L.lane_store v0) ->
 Store.acc (2%num) (L.lane_store v0)=[::false] ->
 Store.acc (312%num) (L.lane_store v1)=[::false;false] ->
 is_zero(Store.acc (8324%num) (L.lane_store v1))=false ->
 Store.acc (41617%num) (L.lane_store v2)=from_nat 7 64 /\
 Store.acc (7967%num) (L.lane_store v2)=from_nat 3 0 /\
 Store.acc (7962%num) (L.lane_store v2)=from_nat 5 1 /\
 Store.acc (7963%num) (L.lane_store v2)=[::true] /\
 Store.acc (7678%num) (L.lane_store v2)=from_nat 64 3211443.
Proof.
 move=> Event Reset Tail Capture.
 have [Op [Fu [Dest [Wen Inst]]]]:=Q.port0_push_then_isu_view choices p0 p1 older i0 s0 i1 s1 v0 v1 Event Reset Tail.
 have [A [F [D W]]]:=dut_add_issue_controls_captured choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Capture Op Fu Dest Wen.
 have Instruction:=I.add_instruction_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Capture Inst.
 repeat split; assumption.
Qed.
Print Assumptions queue_add_controls_three_views.
