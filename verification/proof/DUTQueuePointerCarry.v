From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueHeadBindings DUTQueueTailBindings ActualFlatEdgeView ActualRegisterLane.
Module DUTQueuePointerCarry.
Theorem actual_carry choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc (314%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) /\
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc (312%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 split.
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry after (314%num) 2 (60%num)
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_prefix DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_split
 DUTQueueHeadBindings.DUTQueueHeadBindings.head_decl_after DUTQueueHeadBindings.DUTQueueHeadBindings.head_pending_frame).
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry after (312%num) 2 (60%num)
 DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_prefix DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before) DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_split
 DUTQueueTailBindings.DUTQueueTailBindings.tail_decl_after DUTQueueTailBindings.DUTQueueTailBindings.tail_pending_frame).
Qed.
Print Assumptions actual_carry.
End DUTQueuePointerCarry.
