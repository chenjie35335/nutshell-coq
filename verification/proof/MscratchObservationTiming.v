From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchRegisterBindings MscratchHistoryFrames MscratchRegisterStep MscratchRegisterObservation ParameterizedRFTransitionCone.
Module MscratchObservationTiming.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma dut_current_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0) (v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (41899%num) (C.current_values (V.view_state v1))=
 Store.acc (41899%num) (C.next_registers (V.view_state v0)).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41899%num) 64 (41545%num)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix
 (V.view_state v0) (V.view_root v0)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after
 MscratchHistoryFrames.MscratchHistoryFrames.dut_pending_frame).
Qed.
Lemma delay_current_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0) (v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (41900%num) (C.current_values (V.view_state v1))=
 Store.acc (41900%num) (C.next_registers (V.view_state v0)).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41900%num) 64 (41545%num)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_prefix
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_suffix
 (V.view_state v0) (V.view_root v0)
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_split
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_decl_after
 MscratchHistoryFrames.MscratchHistoryFrames.delay_pending_frame).
Qed.
Theorem delayed_new_value choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 Store.acc (41900%num) (C.current_values (V.view_state v2))=
 C.fit (Fuint 64) (Store.acc (41899%num) (C.next_registers (V.view_state v0))).
Proof.
 rewrite (delay_current_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2).
 rewrite (MscratchRegisterStep.MscratchRegisterStep.mscratch_delay_next v1).
 change (C.fit (Fuint 64) (Store.acc (41899%num) (C.current_values (V.view_state v1)))=
 C.fit (Fuint 64) (Store.acc (41899%num) (C.next_registers (V.view_state v0)))).
 rewrite (dut_current_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1). reflexivity.
Qed.
Theorem checker_observes_new_value choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 Store.acc (8521%num) (C.current_values (V.view_state v2))=
 C.fit (Fuint 64) (Store.acc (41899%num) (C.next_registers (V.view_state v0))).
Proof.
 have Timing:=delayed_new_value choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2.
 have Width:size (Store.acc (41900%num) (C.current_values (V.view_state v2)))=64.
 { by rewrite Timing ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 rewrite (MscratchRegisterObservation.MscratchRegisterObservation.delay_observed v2 Width). exact Timing.
Qed.
Print Assumptions delayed_new_value.
Print Assumptions checker_observes_new_value.
End MscratchObservationTiming.
