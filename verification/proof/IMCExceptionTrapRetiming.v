From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require ReferenceMTrapCSRBindings ReferenceTValCSRBindings MscratchHistoryFrames.
From NutProof Require IMCExceptionCSRObservation.
Module IMCExceptionTrapRetiming.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionCSRObservation.IMCExceptionCSRObservation.

Inductive saved := Machine (k:DUTMTrapCSRBindings.DUTMTrapCSRBindings.kind)
                 | Tval (k:DUTTValCSRBindings.DUTTValCSRBindings.kind).
Definition dreg tag delay := match tag with
 | Machine k=>DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay
 | Tval k=>DUTTValCSRBindings.DUTTValCSRBindings.target k delay end.
Definition rreg tag := match tag with
 | Machine k=>ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k
 | Tval k=>ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg k end.
Lemma known tag delay : dreg tag delay \in nut_initial_known.
Proof. destruct tag as [k|k];destruct k,delay;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp nut_initial_known.

(* At the checker edge the delayed DUT register corresponds to the
   reference update being computed at that edge. *)
Definition paired tag (wires next:Store.t) :=
 Store.acc (dreg tag true) wires = low 64 (Store.acc (rreg tag) next).

Section Adjacent.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v0:edge_view choices p0 older i0 s0)
 (v1:edge_view choices p1 s0 i1 s1).
Local Notation n0 := (LoCircuit.LoCircuit.next_registers (view_state v0)).
Lemma dut_carry tag delay :
 Store.acc (dreg tag delay) (lane_store v1) = Store.acc (dreg tag delay) n0.
Proof.
 have Frame:=MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ (known tag delay).
 destruct tag as [k|k].
 - exact(lane_current_carry v1 _ 64 41545%num
     (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k delay)
     (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k delay)
     (view_state v0) (view_root v0)
     (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k delay)
     (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k delay) Frame).
 - exact(lane_current_carry v1 _ 64 41545%num
     (DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k delay)
     (DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k delay)
     (view_state v0) (view_root v0)
     (DUTTValCSRBindings.DUTTValCSRBindings.decl_split k delay)
     (DUTTValCSRBindings.DUTTValCSRBindings.decl_after k delay) Frame).
Qed.
Lemma ref_carry tag :
 Store.acc (rreg tag) (lane_store v1) = Store.acc (rreg tag) n0.
Proof.
 destruct tag as [k|k].
 - exact(lane_current_carry v1 _ 64 8903%num
     (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_prefix k)
     (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_suffix k)
     (view_state v0) (view_root v0)
     (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_split k)
     (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_after k)
     (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending_frame k)).
 - exact(lane_current_carry v1 _ 64 8903%num
     (ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_prefix k)
     (ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_suffix k)
     (view_state v0) (view_root v0)
     (ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_split k)
     (ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_after k)
     (ReferenceTValCSRBindings.ReferenceTValCSRBindings.pending_frame k)).
Qed.
Theorem one_edge tag :
 Store.acc (dreg tag true) (lane_store v1) = low 64 (Store.acc (dreg tag false) (lane_store v0)).
Proof.
 rewrite (dut_carry tag true). destruct tag as [k|k].
 - exact(machine_copy v0 k).
 - exact(tval_copy v0 k).
Qed.
End Adjacent.

Section Execution.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation ex_next := (LoCircuit.LoCircuit.next_registers (view_state ex)).
Local Notation wb_next := (LoCircuit.LoCircuit.next_registers (view_state wb)).
Local Notation obs_next := (LoCircuit.LoCircuit.next_registers (view_state obs)).

Theorem two_edges tag :
 Store.acc (dreg tag true) (lane_store obs) = low 64 (Store.acc (dreg tag false) ex_next).
Proof. by rewrite (one_edge wb obs tag) (dut_carry ex wb tag false). Qed.

(* Pointwise matching on a new trap only compares the corresponding
   register writes at EX and at the checker two edges later. *)
Theorem matched_update tag :
 Store.acc (dreg tag false) ex_next=Store.acc (rreg tag) obs_next ->
 paired tag (lane_store obs) obs_next.
Proof. move=>Write. unfold paired. by rewrite two_edges Write. Qed.

(* An ordinary step carries the previous checker correspondence through
   both registers and the delayed copy, even with nonzero saved values. *)
Theorem paired_hold tag :
 paired tag (lane_store wb) wb_next ->
 Store.acc (dreg tag false) ex_next=low 64 (Store.acc (dreg tag false) (lane_store ex)) ->
 Store.acc (rreg tag) obs_next=low 64 (Store.acc (rreg tag) (lane_store obs)) ->
 paired tag (lane_store obs) obs_next.
Proof.
 unfold paired. move=>Previous DUT Ref.
 rewrite two_edges DUT Ref (ref_carry wb obs tag) !(low_low _ (leqnn 64)).
 rewrite (one_edge ex wb tag) in Previous. exact Previous.
Qed.
End Execution.
Print Assumptions two_edges.
Print Assumptions matched_update.
Print Assumptions paired_hold.
End IMCExceptionTrapRetiming.
