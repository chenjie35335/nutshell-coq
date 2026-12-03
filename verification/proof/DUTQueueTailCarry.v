From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueTailBindings.
Module QueueTailCarry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueTailBindings.DUTQueueTailBindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma current_tail choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (312%num)(L.lane_store after)=Store.acc (312%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (312%num) 2 (60%num) B.tail_decl_prefix B.tail_decl_suffix (V.view_state before)(V.view_root before) B.tail_decl_split B.tail_decl_after B.tail_pending_frame).
Qed.
Print Assumptions current_tail.
End QueueTailCarry.
