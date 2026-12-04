From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane EXValidTransition EXValidFields EXValidBindings
 DUTIssueInstructionHold DUTIssueControlHold DUTIssueOperandHold
 DUTIssueInstructionContract DUTIssueControlContract DUTIssueOperandContract ALUWritebackPipelineContracts.
Module EXPipelineStateTransition.
(* This snapshot covers only the named EX fields. PC and effective write-enable
   are deliberately absent: raw_wen is the decoder's uncorrected write intent.
   Fits normalize payload observation without requiring caller width premises. *)
Record stage_snapshot := StageSnapshot {
 stage_valid: bits; stage_instruction: bits; stage_op: bits; stage_fu: bits;
 stage_rd: bits; stage_raw_wen: bits; stage_left: bits; stage_right: bits }.
Definition ex_snapshot (s:Store.t) : stage_snapshot :=
 {|stage_valid := Store.acc (8009%num) (s);
 stage_instruction := LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (7678%num) (s));
 stage_op := Store.acc (41617%num) (s);
 stage_fu := Store.acc (7967%num) (s);
 stage_rd := Store.acc (7962%num) (s);
 stage_raw_wen := Store.acc (7963%num) (s);
 stage_left := LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (7574%num) (s));
 stage_right := LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (7572%num) (s))|}.
Definition issue_snapshot (s:Store.t) : stage_snapshot :=
 {|stage_valid := [::true];
 stage_instruction := LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (8378%num) (s));
 stage_op := LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (8336%num) (s));
 stage_fu := LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc (8337%num) (s));
 stage_rd := LoCircuit.LoCircuit.fit (Fuint 5) (Store.acc (8332%num) (s));
 stage_raw_wen := LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (8333%num) (s));
 stage_left := LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (8326%num) (s));
 stage_right := LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (8325%num) (s))|}.
Theorem ex_stage_hold_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
is_zero(Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=true ->
 is_zero(Store.acc (8381%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=true ->
 is_zero(Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=true ->
 is_zero(Store.acc (8384%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=true ->
ex_snapshot (ActualRegisterLane.ActualRegisterLane.lane_store v1) = ex_snapshot (ActualRegisterLane.ActualRegisterLane.lane_store v0).
Proof.
 move=> Reset Flush Capture Consume.
 have Valid:=EXValidTransition.EXValidTransition.valid_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1.
 rewrite Reset Flush Capture Consume in Valid.
 have Prior:Store.acc (8009%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0)=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0)).
 { apply EXValidFields.EXValidFields.control_reference.
 - cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto.
 - cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto. }
 rewrite -Prior in Valid.
 have Instruction:=DUTIssueInstructionHold.DUTIssueInstructionHold.issue_instruction_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have [Op [FU [RD Wen]]]:=DUTIssueControlHold.DUTIssueControlHold.issue_controls_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have Left:=DUTIssueOperandHold.DUTIssueOperandHold.issue_left_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have Right:=DUTIssueOperandHold.DUTIssueOperandHold.issue_right_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 unfold ex_snapshot.
 rewrite Valid Instruction Op FU RD Wen Left Right.
 by rewrite !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions ex_stage_hold_two_views.
Theorem ex_stage_capture_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
is_zero(Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=true ->
 is_zero(Store.acc (8381%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=true ->
 is_zero(Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
ex_snapshot (ActualRegisterLane.ActualRegisterLane.lane_store v1) = issue_snapshot (ActualRegisterLane.ActualRegisterLane.lane_store v0).
Proof.
 move=> Reset Flush Capture.
 have Valid:=EXValidTransition.EXValidTransition.valid_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1.
 rewrite Reset Flush Capture in Valid.
 have Instruction:=DUTIssueInstructionContract.DUTIssueInstructionContract.issue_instruction_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have [Op [FU [RD Wen]]]:=DUTIssueControlContract.DUTIssueControlContract.issue_controls_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have Left:=DUTIssueOperandContract.DUTIssueOperandContract.issue_left_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have Right:=DUTIssueOperandContract.DUTIssueOperandContract.issue_right_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 unfold ex_snapshot, issue_snapshot.
 rewrite Valid Instruction Op FU RD Wen Left Right.
 by rewrite !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions ex_stage_capture_two_views.
End EXPipelineStateTransition.
