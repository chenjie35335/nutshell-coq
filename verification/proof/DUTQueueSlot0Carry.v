From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueSlot0Bindings.
Module QueueSlot0Carry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueSlot0Bindings.DUTQueueSlot0Bindings.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma current_func choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (848%num)(L.lane_store after)=Store.acc (848%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (848%num) 7 (60%num) B.func_decl_prefix B.func_decl_suffix (V.view_state before)(V.view_root before) B.func_decl_split B.func_decl_after B.func_pending_frame).
Qed.
Print Assumptions current_func.
Lemma current_fu choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (851%num)(L.lane_store after)=Store.acc (851%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (851%num) 3 (60%num) B.fu_decl_prefix B.fu_decl_suffix (V.view_state before)(V.view_root before) B.fu_decl_split B.fu_decl_after B.fu_pending_frame).
Qed.
Print Assumptions current_fu.
Lemma current_dest choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (836%num)(L.lane_store after)=Store.acc (836%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (836%num) 5 (60%num) B.dest_decl_prefix B.dest_decl_suffix (V.view_state before)(V.view_root before) B.dest_decl_split B.dest_decl_after B.dest_pending_frame).
Qed.
Print Assumptions current_dest.
Lemma current_wen choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (839%num)(L.lane_store after)=Store.acc (839%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (839%num) 1 (60%num) B.wen_decl_prefix B.wen_decl_suffix (V.view_state before)(V.view_root before) B.wen_decl_split B.wen_decl_after B.wen_pending_frame).
Qed.
Print Assumptions current_wen.
Lemma current_instr choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 Store.acc (974%num)(L.lane_store after)=Store.acc (974%num)(C.next_registers(V.view_state before)).
Proof.
 exact(L.lane_current_carry after (974%num) 64 (60%num) B.instr_decl_prefix B.instr_decl_suffix (V.view_state before)(V.view_root before) B.instr_decl_split B.instr_decl_after B.instr_pending_frame).
Qed.
Print Assumptions current_instr.
End QueueSlot0Carry.
