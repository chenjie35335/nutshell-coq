From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTADDOperandHistory DUTQueueOperandSelector ActualFlatEdgeView ActualRegisterLane.
Module AH := ActualFlatEdgeView.ActualFlatEdgeView.
Module AHL := ActualRegisterLane.ActualRegisterLane.
Theorem queue_add_left_operand_two_views choices first_phase phase older first_inputs middle inputs states
 (before:AH.edge_view choices first_phase older first_inputs middle)
 (after:AH.edge_view choices phase middle inputs states) ex1 wb1 ex2 wb2 :
 is_zero(Store.acc (8324%num)(AHL.lane_store before))=false ->
 Store.acc (312%num) (AHL.lane_store before) = [::false;false] ->
 Store.acc (857%num) (AHL.lane_store before) = from_nat 1 0 ->
 Store.acc (854%num) (AHL.lane_store before) = from_nat 1 0 ->
 Store.acc (845%num) (AHL.lane_store before) = from_nat 5 2 ->
 Store.acc (842%num) (AHL.lane_store before) = from_nat 5 3 ->
 Store.acc (46007%num) (AHL.lane_store before) = [::ex1] ->
 Store.acc (46181%num) (AHL.lane_store before) = [::wb1] ->
 Store.acc (46006%num) (AHL.lane_store before) = [::ex2] ->
 Store.acc (46130%num) (AHL.lane_store before) = [::wb2] ->
 Store.acc (41619%num) (AHL.lane_store after) =
 low 64 (if ex1 then Store.acc (8017%num) (AHL.lane_store before)
 else if wb1 then Store.acc (8025%num) (AHL.lane_store before)
 else Store.acc (45960%num) (AHL.lane_store before)).
Proof.
 move=> Capture Tail Src1 Src2 Rs1 Rs2 Ex1 Wb1 Ex2 Wb2.
 have Values := queue_operand_selector_values choices first_phase older first_inputs middle before
   ex1 wb1 ex2 wb2 Tail Src1 Src2 Rs1 Rs2 Ex1 Wb1 Ex2 Wb2.
 exact (add_left_operand_two_views choices first_phase phase older first_inputs middle inputs states
   before after ex1 wb1 ex2 wb2 Capture Values).
Qed.
Print Assumptions queue_add_left_operand_two_views.
Theorem queue_add_right_operand_two_views choices first_phase phase older first_inputs middle inputs states
 (before:AH.edge_view choices first_phase older first_inputs middle)
 (after:AH.edge_view choices phase middle inputs states) ex1 wb1 ex2 wb2 :
 is_zero(Store.acc (8324%num)(AHL.lane_store before))=false ->
 Store.acc (312%num) (AHL.lane_store before) = [::false;false] ->
 Store.acc (857%num) (AHL.lane_store before) = from_nat 1 0 ->
 Store.acc (854%num) (AHL.lane_store before) = from_nat 1 0 ->
 Store.acc (845%num) (AHL.lane_store before) = from_nat 5 2 ->
 Store.acc (842%num) (AHL.lane_store before) = from_nat 5 3 ->
 Store.acc (46007%num) (AHL.lane_store before) = [::ex1] ->
 Store.acc (46181%num) (AHL.lane_store before) = [::wb1] ->
 Store.acc (46006%num) (AHL.lane_store before) = [::ex2] ->
 Store.acc (46130%num) (AHL.lane_store before) = [::wb2] ->
 Store.acc (41618%num) (AHL.lane_store after) =
 low 64 (if ex2 then Store.acc (8017%num) (AHL.lane_store before)
 else if wb2 then Store.acc (8025%num) (AHL.lane_store before)
 else Store.acc (45957%num) (AHL.lane_store before)).
Proof.
 move=> Capture Tail Src1 Src2 Rs1 Rs2 Ex1 Wb1 Ex2 Wb2.
 have Values := queue_operand_selector_values choices first_phase older first_inputs middle before
   ex1 wb1 ex2 wb2 Tail Src1 Src2 Rs1 Rs2 Ex1 Wb1 Ex2 Wb2.
 exact (add_right_operand_two_views choices first_phase phase older first_inputs middle inputs states
   before after ex1 wb1 ex2 wb2 Capture Values).
Qed.
Print Assumptions queue_add_right_operand_two_views.
