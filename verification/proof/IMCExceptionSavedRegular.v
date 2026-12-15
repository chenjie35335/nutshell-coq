From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionTrapHold IMCExceptionReferenceHold.
Module IMCExceptionSavedRegular.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionReferenceHold.IMCExceptionReferenceHold.
Local Opaque TE.vtyp.
Definition saved_pair {choices phase prev inputs states}
 (v:edge_view choices phase prev inputs states) : Prop :=
 forall k, paired (Machine k) (lane_store v) (LoCircuit.LoCircuit.next_registers (view_state v)).

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).

(* Old MEPC and MCAUSE are arbitrary. This branch consumes only the
   preceding checker relation and the two ordinary local steps. *)
Theorem regular :
 saved_pair wb ->
 is_zero (Store.acc 41544%num d)=true ->
 is_zero (Store.acc 42680%num d)=true ->
 is_zero (Store.acc 43804%num d)=true ->
 is_zero (Store.acc 8902%num r)=true ->
 ordinary r ->
 saved_pair obs.
Proof.
 move=>Prev Reset Clear NoWrite RReset Step k.
 have [DE DC]:=IMCExceptionTrapHold.IMCExceptionTrapHold.machine_hold ex Reset Clear NoWrite.
 have [RE RC]:=next_hold obs RReset Step.
 apply (paired_hold ex wb obs (Machine k) (Prev k)).
 - destruct k;[exact DE|exact DC].
 - destruct k;[exact RE|exact RC].
Qed.

End Actual.
End IMCExceptionSavedRegular.
