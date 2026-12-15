From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionDelayedCSR
 IMCExceptionTrapNext IMCExceptionTvalClear IMCExceptionTvalHold
 IMCExceptionReferenceTValHold IMCExceptionReferenceTValPayload.

Module IMCExceptionZeroTvalRef.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Import IMCExceptionReferenceTVal.IMCExceptionReferenceTVal.
Local Opaque Store.acc TE.vtyp.

Definition tag := Tval DUTTValCSRBindings.DUTTValCSRBindings.MTVal.
Definition paired_mtval {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :=
 paired tag (lane_store v) (LoCircuit.LoCircuit.next_registers (view_state v)).

(* Assertion 31 uses the delayed DUT register and the current reference output. *)
Theorem checked {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) :
 paired_mtval v -> is_zero (Store.acc 8902%num (lane_store v))=true ->
 original MTVal choices phase states.
Proof.
 move=>Pair Reset.
 have RM:=proj2 (IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear v Reset).
 have WM:=proj2 (ports v).
 change (Store.acc 41882%num (lane_store v)=low 64 (Store.acc 9665%num
    (LoCircuit.LoCircuit.next_registers (view_state v)))) in Pair.
 apply (IMCExceptionDelayedCSR.IMCExceptionDelayedCSR.from_delayed v MTVal
   ltac:(right;left;reflexivity)).
 change (low 64 (Store.acc 41882%num (lane_store v))=Store.acc 8981%num (lane_store v)).
 by rewrite Pair RM WM !(low_low _ (leqnn 64)).
Qed.

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).
Local Notation dn := (LoCircuit.LoCircuit.next_registers (view_state ex)).
Local Notation rn := (LoCircuit.LoCircuit.next_registers (view_state obs)).

Theorem regular :
 paired_mtval wb ->
 is_zero (Store.acc 41544%num d)=true ->
 is_zero (Store.acc 42680%num d)=true ->
 is_zero (Store.acc 43804%num d)=true ->
 is_zero (Store.acc 43618%num d)=true ->
 is_zero (Store.acc 43598%num d)=true ->
 is_zero (Store.acc 8902%num r)=true ->
 ordinary r ->
 paired_mtval obs.
Proof.
 move=>Old Reset NoTrap Nonwrite NoPF NoMis RefReset Normal.
 apply (paired_hold ex wb obs tag Old).
 - exact (IMCExceptionTvalHold.IMCExceptionTvalHold.machine_tval_hold
     ex Reset NoTrap Nonwrite NoPF NoMis).
 - exact (proj2 (IMCExceptionReferenceTValHold.IMCExceptionReferenceTValHold.next_hold
     obs RefReset Normal)).
Qed.

(* Both sides overwrite MTVAL. The reference software write guards affect
   the supervisor register only on this path. *)
Theorem zero_update :
 is_zero (Store.acc 41544%num d)=true ->
 is_zero (Store.acc 42784%num d)=true ->
 Store.acc 42657%num d=[::false] ->
 is_zero (Store.acc 42680%num d)=false ->
 is_zero (Store.acc 43618%num d)=true ->
 is_zero (Store.acc 43598%num d)=true ->
 is_zero (Store.acc 8902%num r)=true ->
 is_zero (Store.acc 9772%num r)=false ->
 is_zero (Store.acc 14810%num r)=false ->
 is_zero (Store.acc 14872%num r)=true ->
 Store.acc 14551%num r=from_nat 8 64 ->
 (Store.acc 14917%num r=from_nat 6 2 \/ Store.acc 14917%num r=from_nat 6 3 \/
  Store.acc 14917%num r=from_nat 6 11) ->
 paired_mtval obs.
Proof.
 move=>Reset Nondeleg IRQ Trap NoPF NoMis RefReset Valid Event Machine XLEN Code.
 apply (matched_update ex wb obs tag).
 change (Store.acc 41881%num dn=Store.acc 9665%num rn).
 have Clear:=IMCExceptionTvalClear.IMCExceptionTvalClear.synchronous_clear ex IRQ NoPF.
 rewrite NoMis in Clear.
 rewrite (IMCExceptionTrapNext.IMCExceptionTrapNext.machine_tval_register ex Reset Trap Nondeleg)
   Clear (proj2 (IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear obs RefReset))
   (IMCExceptionReferenceTValPayload.IMCExceptionReferenceTValPayload.machine_mtval
    obs Valid Event Machine XLEN).
 case:Code=>[C|[C|C]]; by rewrite C.
Qed.

Theorem zero_trap :
 is_zero (Store.acc 41544%num d)=true ->
 is_zero (Store.acc 42784%num d)=true ->
 Store.acc 42657%num d=[::false] ->
 is_zero (Store.acc 42680%num d)=false ->
 is_zero (Store.acc 43618%num d)=true ->
 is_zero (Store.acc 43598%num d)=true ->
 is_zero (Store.acc 8902%num r)=true ->
 is_zero (Store.acc 9772%num r)=false ->
 is_zero (Store.acc 14810%num r)=false ->
 no_csr_instruction r ->
 is_zero (Store.acc 14872%num r)=true ->
 Store.acc 14551%num r=from_nat 8 64 ->
 (Store.acc 14917%num r=from_nat 6 2 \/ Store.acc 14917%num r=from_nat 6 3 \/
  Store.acc 14917%num r=from_nat 6 11) ->
 paired_mtval obs.
Proof.
 move=>Reset Nondeleg IRQ Trap NoPF NoMis RefReset Valid Event _.
 exact (zero_update Reset Nondeleg IRQ Trap NoPF NoMis RefReset Valid Event).
Qed.
End Actual.
End IMCExceptionZeroTvalRef.
