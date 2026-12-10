From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTQueueHeadBindings ALUWritebackPipelineContracts.
Module DUTQueueHeadIndex.
Theorem actual_head_index choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let index := to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) in
 index < 4 /\ Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 index.
Proof.
 cbn zeta.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after (314%num) 2 (60%num)
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_prefix DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_split DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_after
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_pending_frame.
 have Fits:=ActualFlatEdgeView.ActualFlatEdgeView.view_fits before.
 rewrite DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_split in Fits.
 have Fitted:=LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_inactive_self choices first_phase [::]
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_prefix DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_suffix
 _ _ _ _ _ (314%num) 2 (60%num)
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_before DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_after Fits.
 have Width : size (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) = 2.
 { rewrite Carry Fitted DUTAdd64Cone.dut_fit_uint_low size_low. reflexivity. }
 split.
 - have Bound:=to_nat_bounded (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
   by rewrite Width in Bound.
 - have Encoding:=from_nat_to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
   rewrite Width in Encoding. symmetry. exact Encoding.
Qed.
Print Assumptions actual_head_index.
End DUTQueueHeadIndex.
