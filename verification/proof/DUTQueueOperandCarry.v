From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueOperandBindings.
Module QueueOperandCarry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueOperandBindings.DUTQueueOperandBindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma current_src1 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (857%num)(L.lane_store after)=Store.acc (857%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (857%num) 1 (60%num) B.src1_decl_prefix B.src1_decl_suffix (V.view_state before)(V.view_root before) B.src1_decl_split B.src1_decl_after B.src1_pending_frame).
Qed.
Print Assumptions current_src1.
Lemma current_src2 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (854%num)(L.lane_store after)=Store.acc (854%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (854%num) 1 (60%num) B.src2_decl_prefix B.src2_decl_suffix (V.view_state before)(V.view_root before) B.src2_decl_split B.src2_decl_after B.src2_pending_frame).
Qed.
Print Assumptions current_src2.
Lemma current_rs1 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (845%num)(L.lane_store after)=Store.acc (845%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (845%num) 5 (60%num) B.rs1_decl_prefix B.rs1_decl_suffix (V.view_state before)(V.view_root before) B.rs1_decl_split B.rs1_decl_after B.rs1_pending_frame).
Qed.
Print Assumptions current_rs1.
Lemma current_rs2 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (842%num)(L.lane_store after)=Store.acc (842%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (842%num) 5 (60%num) B.rs2_decl_prefix B.rs2_decl_suffix (V.view_state before)(V.view_root before) B.rs2_decl_split B.rs2_decl_after B.rs2_pending_frame).
Qed.
Print Assumptions current_rs2.
End QueueOperandCarry.
