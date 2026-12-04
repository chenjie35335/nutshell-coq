From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane EXConsumeCapture
 EXValidTransition EXValidFields EXValidBindings WBUValidTransition
 PipelineFlushCoherence DUTIssueCaptureProgress ScoreboardWBWriterOrigin.
Module EXWBTokenConservation.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Definition active (s:Store.t) (id:VarOrder.T) := ~~ is_zero (Store.acc id s).
Definition count (b:bool) : nat := if b then 1 else 0.

(* Normal-branch occupancy only. No claim of eventual completion, ISA
   correctness, or globally unique retirement is made by this interface. *)
Theorem normal_valid_events choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (1297%num) (L.lane_store v0)) = true ->
 is_zero (Store.acc (8381%num) (L.lane_store v0)) = true ->
 active (L.lane_store v1) (8009%num) =
   (active (L.lane_store v0) (8324%num) ||
    (active (L.lane_store v0) (8009%num) &&
     ~~ active (L.lane_store v0) (8256%num))) /\
 active (L.lane_store v1) (7921%num) = active (L.lane_store v0) (8256%num).
Proof.
 move=> Reset Flush.
 have EX := EXValidTransition.EXValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have WB := WBUValidTransition.WBUValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have [_ FlushSame] := PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal
   choices p0 older i0 s0 v0.
 have WBFlush : is_zero (Store.acc (8320%num) (L.lane_store v0)) = true by rewrite -FlushSame.
 have Observed : Store.acc (8009%num) (L.lane_store v0) =
   C.fit (Fuint 1) (Store.acc (7680%num) (L.lane_store v0)).
 { apply EXValidFields.EXValidFields.control_reference;
   [cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto |
    cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto]. }
 rewrite Reset Flush (EXConsumeCapture.EXConsumeCapture.consume_capture_zero_equal v0) -Observed in EX.
 rewrite Reset WBFlush in WB.
 unfold active. rewrite EX WB.
 by case: (is_zero (Store.acc (8324%num) (L.lane_store v0)));
    case: (is_zero (Store.acc (8256%num) (L.lane_store v0)));
    case: (is_zero (Store.acc (8009%num) (L.lane_store v0))).
Qed.

Theorem normal_token_conservation choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (1297%num) (L.lane_store v0)) = true ->
 is_zero (Store.acc (8381%num) (L.lane_store v0)) = true ->
 count (active (L.lane_store v1) (8009%num)) +
 count (active (L.lane_store v1) (7921%num)) =
 count (active (L.lane_store v0) (8009%num)) +
 count (active (L.lane_store v0) (8324%num)).
Proof.
 move=> Reset Flush.
 have [EX WB] := normal_valid_events choices p0 p1 older i0 s0 i1 s1 v0 v1 Reset Flush.
 have CaptureLive := ScoreboardWBWriterOrigin.ScoreboardWBWriterOrigin.wb_capture_implies_ex_valid v0.
 have Progress := DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb
   choices p0 older i0 s0 v0.
 rewrite EX WB. unfold active, count.
 move: CaptureLive Progress.
 case: (is_zero (Store.acc (8324%num) (L.lane_store v0)));
 case: (is_zero (Store.acc (8256%num) (L.lane_store v0)));
 case: (is_zero (Store.acc (8009%num) (L.lane_store v0)));
 cbn; intuition congruence.
Qed.
Print Assumptions normal_valid_events.
Print Assumptions normal_token_conservation.
End EXWBTokenConservation.
