From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTIssueControlContract.
Module DAV := ActualFlatEdgeView.ActualFlatEdgeView.
Module DAL := ActualRegisterLane.ActualRegisterLane.
Theorem dut_add_issue_controls_captured choices first_phase phase older first_inputs middle inputs states
 (before:DAV.edge_view choices first_phase older first_inputs middle)
 (after:DAV.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(DAL.lane_store before))=false ->
 Store.acc (8336%num)(DAL.lane_store before)=from_nat 7 64 ->
 Store.acc (8337%num)(DAL.lane_store before)=from_nat 3 0 ->
 Store.acc (8332%num)(DAL.lane_store before)=from_nat 5 1 ->
 Store.acc (8333%num)(DAL.lane_store before)=[::true] ->
 Store.acc (41617%num)(DAL.lane_store after)=from_nat 7 64 /\
 Store.acc (7967%num)(DAL.lane_store after)=from_nat 3 0 /\
 Store.acc (7962%num)(DAL.lane_store after)=from_nat 5 1 /\
 Store.acc (7963%num)(DAL.lane_store after)=[::true].
Proof.
 move=> Capture Op Fu Dest Wen.
 have [OpCaptured [FuCaptured [DestCaptured WenCaptured]]] := DUTIssueControlContract.DUTIssueControlContract.issue_controls_two_views choices first_phase phase older first_inputs middle inputs states before after Capture.
 split;first by rewrite OpCaptured Op.
 split;first by rewrite FuCaptured Fu.
 split;[by rewrite DestCaptured Dest|by rewrite WenCaptured Wen].
Qed.
Print Assumptions dut_add_issue_controls_captured.
