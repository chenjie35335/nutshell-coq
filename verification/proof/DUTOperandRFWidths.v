From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTOperandRFBindings DUTOperandRFCarry DUTAdd64Cone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTOperandRFBindings.DUTOperandRFBindings.
Module K:=DUTOperandRFCarry.OperandRFCarry.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem rs1_next_width choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc (45960%num)(C.next_registers(V.view_state view)))=64.
Proof.
 have [word [Value Next]]:=L.lane_driver_value view (45960%num) 64 (8145%num)
 B.rs1_decl_prefix B.rs1_decl_suffix B.rs1_drive_prefix B.rs1_drive_suffix B.rs1_driver_body
 B.rs1_decl_split B.rs1_drive_split B.rs1_reg_member B.rs1_decl_before B.rs1_decl_after B.rs1_drive_after.
 by rewrite Next dut_fit_uint_low size_low.
Qed.
Theorem rs1_current_width choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 size(Store.acc (45960%num)(L.lane_store v1))=64.
Proof.
 rewrite (K.current_rs1 choices p0 p1 older i0 s0 i1 s1 v0 v1).
 exact (rs1_next_width choices p0 older i0 s0 v0).
Qed.
Print Assumptions rs1_current_width.
Theorem rs2_next_width choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc (45957%num)(C.next_registers(V.view_state view)))=64.
Proof.
 have [word [Value Next]]:=L.lane_driver_value view (45957%num) 64 (8145%num)
 B.rs2_decl_prefix B.rs2_decl_suffix B.rs2_drive_prefix B.rs2_drive_suffix B.rs2_driver_body
 B.rs2_decl_split B.rs2_drive_split B.rs2_reg_member B.rs2_decl_before B.rs2_decl_after B.rs2_drive_after.
 by rewrite Next dut_fit_uint_low size_low.
Qed.
Theorem rs2_current_width choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 size(Store.acc (45957%num)(L.lane_store v1))=64.
Proof.
 rewrite (K.current_rs2 choices p0 p1 older i0 s0 i1 s1 v0 v1).
 exact (rs2_next_width choices p0 older i0 s0 v0).
Qed.
Print Assumptions rs2_current_width.
