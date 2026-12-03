From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTOperandRFBindings.
Module OperandRFCarry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTOperandRFBindings.DUTOperandRFBindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma current_rs1 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (45960%num)(L.lane_store after)=Store.acc (45960%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (45960%num) 64 (8145%num) B.rs1_decl_prefix B.rs1_decl_suffix (V.view_state before)(V.view_root before) B.rs1_decl_split B.rs1_decl_after B.rs1_pending_frame).
Qed.
Print Assumptions current_rs1.
Lemma current_rs2 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (45957%num)(L.lane_store after)=Store.acc (45957%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (45957%num) 64 (8145%num) B.rs2_decl_prefix B.rs2_decl_suffix (V.view_state before)(V.view_root before) B.rs2_decl_split B.rs2_decl_after B.rs2_pending_frame).
Qed.
Print Assumptions current_rs2.
End OperandRFCarry.
