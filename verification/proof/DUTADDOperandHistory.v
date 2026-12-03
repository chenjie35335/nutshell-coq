From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone DUTISUADDOperands DUTIssueALUOperands DUTOperandSelectors ActualFlatEdgeView ActualRegisterLane.
Module AH := ActualFlatEdgeView.ActualFlatEdgeView.
Module AHL := ActualRegisterLane.ActualRegisterLane.
Theorem add_left_operand_two_views choices first_phase phase older first_inputs middle inputs states
 (before:AH.edge_view choices first_phase older first_inputs middle)
 (after:AH.edge_view choices phase middle inputs states) ex1 wb1 ex2 wb2 :
 is_zero(Store.acc (8324%num)(AHL.lane_store before))=false ->
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (AHL.lane_store before) = word) ->
 Store.acc (41619%num) (AHL.lane_store after) =
 low 64 (if ex1 then Store.acc (8017%num) (AHL.lane_store before)
 else if wb1 then Store.acc (8025%num) (AHL.lane_store before)
 else Store.acc (45960%num) (AHL.lane_store before)).
Proof.
 move=> Capture Values.
 rewrite (issue_left_alu_two_views choices first_phase phase older first_inputs middle inputs states before after Capture).
 rewrite (isu_add_left_operand choices first_phase older first_inputs middle before ex1 wb1 ex2 wb2 Values).
 rewrite dut_fit_uint_low. exact (@low_low _ 64 64 (leqnn 64)).
Qed.
Print Assumptions add_left_operand_two_views.
Theorem add_right_operand_two_views choices first_phase phase older first_inputs middle inputs states
 (before:AH.edge_view choices first_phase older first_inputs middle)
 (after:AH.edge_view choices phase middle inputs states) ex1 wb1 ex2 wb2 :
 is_zero(Store.acc (8324%num)(AHL.lane_store before))=false ->
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (AHL.lane_store before) = word) ->
 Store.acc (41618%num) (AHL.lane_store after) =
 low 64 (if ex2 then Store.acc (8017%num) (AHL.lane_store before)
 else if wb2 then Store.acc (8025%num) (AHL.lane_store before)
 else Store.acc (45957%num) (AHL.lane_store before)).
Proof.
 move=> Capture Values.
 rewrite (issue_right_alu_two_views choices first_phase phase older first_inputs middle inputs states before after Capture).
 rewrite (isu_add_right_operand choices first_phase older first_inputs middle before ex1 wb1 ex2 wb2 Values).
 rewrite dut_fit_uint_low. exact (@low_low _ 64 64 (leqnn 64)).
Qed.
Print Assumptions add_right_operand_two_views.
