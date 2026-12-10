From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MstatusRegisterBindings MstatusRegisterStep MscratchHistoryFrames.
Module MstatusRetiming.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41901%num)) nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_initial_known). Qed.
Lemma delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41902%num)) nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_initial_known). Qed.
Theorem adjacent_carry choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (41901%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=
 Store.acc (41901%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)) /\
 Store.acc (41902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=
 Store.acc (41902%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)).
Proof.
 split.
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41901%num) 64 (41545%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_dut_decl_after dut_pending_frame).
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41902%num) 64 (41545%num)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_prefix MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_split MstatusRegisterBindings.MstatusRegisterBindings.mstatus_delay_decl_after delay_pending_frame).
Qed.
Theorem two_step_delay choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 Store.acc (41902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v2))=
 LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (41901%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))).
Proof.
 have [Current _]:=adjacent_carry choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have [_ Delayed]:=adjacent_carry choices p1 p2 s0 i1 s1 i2 s2 v1 v2.
 rewrite Delayed (MstatusRegisterStep.MstatusRegisterStep.mstatus_delay_next v1).
 change (LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (41901%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)))=LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (41901%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))).
 by rewrite Current.
Qed.
Print Assumptions adjacent_carry.
Print Assumptions two_step_delay.
End MstatusRetiming.
