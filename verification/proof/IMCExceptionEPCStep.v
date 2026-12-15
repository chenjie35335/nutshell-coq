From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualReferenceReset.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionTrapPCLink IMCExceptionReferenceEvent
 IMCExceptionReferenceCause IMCExceptionDelayedCSR IMCExceptionTrapHold IMCExceptionReferenceHold.
Module IMCExceptionEPCStep.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceEvent.IMCExceptionReferenceMachine.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Definition tag := Machine DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC.
Definition paired_epc {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :=
 paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers(view_state v)).

Theorem checked {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :
 paired_epc v -> is_zero(Store.acc 8902%num(lane_store v))=true ->
 original MEPC choices phase states.
Proof.
 move=>PC Reset.
 have Output:=next_output v DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC Reset.
 change(Store.acc 41886%num(lane_store v)=low 64(Store.acc 9669%num
      (LoCircuit.LoCircuit.next_registers(view_state v)))) in PC.
 change(Store.acc 9669%num(LoCircuit.LoCircuit.next_registers(view_state v))=Store.acc 8987%num(lane_store v)) in Output.
 apply(IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.from_delayed v MEPC
     ltac:(right;right;right;left;reflexivity)).
 change(low 64(Store.acc 41886%num(lane_store v))=Store.acc 8987%num(lane_store v)).
 by rewrite PC Output (IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.wire
     v 32 8987%num 9820%num Logic.eq_refl Logic.eq_refl Logic.eq_refl) !(low_low _ (leqnn 64)).
Qed.

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).

Theorem regular :
 paired_epc wb ->
 is_zero(Store.acc 41544%num d)=true ->
 is_zero(Store.acc 42680%num d)=true ->
 is_zero(Store.acc 43804%num d)=true ->
 is_zero(Store.acc 8902%num r)=true ->
 IMCExceptionReferenceHold.IMCExceptionReferenceHold.ordinary r ->
 paired_epc obs.
Proof.
 move=>Old Reset Quiet Inactive RReset Normal.
 apply(paired_hold ex wb obs tag Old).
 - exact(proj1(IMCExceptionTrapHold.IMCExceptionTrapHold.machine_hold ex Reset Quiet Inactive)).
 - exact(proj1(IMCExceptionReferenceHold.IMCExceptionReferenceHold.next_hold obs RReset Normal)).
Qed.

(* MEPC records the owner PC independently of which exception won. *)
Theorem trapping :
 is_zero(Store.acc 8256%num d)=false ->
 is_zero(Store.acc 41544%num d)=true ->
 is_zero(Store.acc 42680%num d)=false ->
 is_zero(Store.acc 42784%num d)=true ->
 Store.acc 42657%num d=[::false] ->
 is_zero(Store.acc 1297%num r)=true ->
 is_zero(Store.acc 9772%num r)=false ->
 is_zero(Store.acc 14810%num r)=false ->
 is_zero(Store.acc 14872%num r)=true ->
 Store.acc 14551%num r=from_nat 8 64 ->
 (paired_epc obs <-> low 64(Store.acc 8601%num r)=low 64(Store.acc 14718%num r)).
Proof.
 move=>Capture Reset Trap DMachine IRQ Clear Valid Event RMachine Xlen.
 have RV64:=proj2(IMCExceptionReferenceCause.IMCExceptionReferenceCause.rv64_flags obs Xlen).
 have RReset:is_zero(Store.acc 8902%num r)=true
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal obs).
 have [_ [Word [RE _]]]:=machine_entry obs RReset Valid Event RMachine RV64.
 have DE:=IMCExceptionTrapPCLink.IMCExceptionTrapPCLink.captured_mepc ex wb obs Capture Reset Trap DMachine IRQ.
 have Delay:=two_edges ex wb obs tag.
 change(Store.acc 41886%num r=low 64(Store.acc 41885%num
    (LoCircuit.LoCircuit.next_registers(view_state ex)))) in Delay.
 change((Store.acc 41886%num r=low 64(Store.acc 9669%num
    (LoCircuit.LoCircuit.next_registers(view_state obs)))) <->
    low 64(Store.acc 8601%num r)=low 64(Store.acc 14718%num r)).
 by rewrite Delay DE RE Word !(low_low _ (leqnn 64)).
Qed.
End Actual.
Print Assumptions trapping.
Print Assumptions regular.
Print Assumptions checked.
End IMCExceptionEPCStep.
