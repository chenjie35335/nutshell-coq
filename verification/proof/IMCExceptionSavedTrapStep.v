From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualReferenceReset.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionWinningCause IMCExceptionReferenceEvent
 IMCExceptionReferenceCause IMCExceptionDelayedCSR IMCExceptionTrapHold IMCExceptionReferenceHold.
Module IMCExceptionSavedTrapStep.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceEvent.IMCExceptionReferenceMachine.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Definition tag := Machine DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause.
Definition paired_cause {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :=
 paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers(view_state v)).

Theorem checked {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :
 paired_cause v -> is_zero(Store.acc 8902%num(lane_store v))=true ->
 original MCause choices phase states.
Proof.
 move=>PC Reset.
 have Output:=next_output v DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause Reset.
 change(Store.acc 41884%num(lane_store v)=low 64(Store.acc 9667%num
      (LoCircuit.LoCircuit.next_registers(view_state v)))) in PC.
 change(Store.acc 9667%num(LoCircuit.LoCircuit.next_registers(view_state v))=Store.acc 8984%num(lane_store v)) in Output.
 apply(IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.from_delayed v MCause
     ltac:(right;right;left;reflexivity)).
 change(low 64(Store.acc 41884%num(lane_store v))=Store.acc 8984%num(lane_store v)).
 by rewrite PC Output (IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.wire
     v 28 8984%num 9818%num Logic.eq_refl Logic.eq_refl Logic.eq_refl) !(low_low _ (leqnn 64)).
Qed.

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).

Theorem regular :
 paired_cause wb ->
 is_zero(Store.acc 41544%num d)=true ->
 is_zero(Store.acc 42680%num d)=true ->
 is_zero(Store.acc 43804%num d)=true ->
 is_zero(Store.acc 8902%num r)=true ->
 IMCExceptionReferenceHold.IMCExceptionReferenceHold.ordinary r ->
 paired_cause obs.
Proof.
 move=>Old Reset Quiet Inactive RReset Normal.
 apply(paired_hold ex wb obs tag Old).
 - exact(proj2(IMCExceptionTrapHold.IMCExceptionTrapHold.machine_hold ex Reset Quiet Inactive)).
 - exact(proj2(IMCExceptionReferenceHold.IMCExceptionReferenceHold.next_hold obs RReset Normal)).
Qed.

(* The cause overwrite needs neither the old cause nor the instruction address.
   In particular no check of the canonicality of that address enters this proof. *)
Theorem trapping kind :
 is_zero(Store.acc 41544%num d)=true ->
 is_zero(Store.acc 42680%num d)=false ->
 is_zero(Store.acc 42784%num d)=true ->
 Store.acc 42657%num d=[::false] ->
 is_zero(Store.acc 1297%num r)=true ->
 is_zero(Store.acc 9772%num r)=false ->
 is_zero(Store.acc 14810%num r)=false ->
 is_zero(Store.acc 14872%num r)=true ->
 Store.acc 14551%num r=from_nat 8 64 ->
 IMCExceptionWinningCause.IMCExceptionWinningCause.winning ex obs kind ->
 paired_cause obs.
Proof.
 move=>Reset Trap DMachine IRQ Clear Valid Event RMachine Xlen Same.
 have RV64:=proj2(IMCExceptionReferenceCause.IMCExceptionReferenceCause.rv64_flags obs Xlen).
 have RReset:is_zero(Store.acc 8902%num r)=true
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal obs).
 have [_ [_ [_ RC]]]:=machine_entry obs RReset Valid Event RMachine RV64.
 have DC:=proj2(IMCExceptionTrapNext.IMCExceptionTrapNext.machine_registers ex Reset Trap DMachine IRQ).
 have [Equal _]:=IMCExceptionWinningCause.IMCExceptionWinningCause.agreement
    ex obs kind Valid Event RMachine Xlen Same.
 apply(matched_update ex wb obs tag).
 exact(Logic.eq_trans DC (Logic.eq_trans Equal (Logic.eq_sym RC))).
Qed.
End Actual.
End IMCExceptionSavedTrapStep.
