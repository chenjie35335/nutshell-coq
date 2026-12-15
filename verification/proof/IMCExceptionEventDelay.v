From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionFaultOwnerValid.
Module IMCExceptionEventDelay.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Local Opaque TE.vtyp.

Section WB.
Context {choices p0 p1 older i0 s0 i1 s1}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1).
Local Notation d := (lane_store ex).
Local Notation w := (lane_store wb).

(* Replay selects the successor in WB. The architectural event bus
   reports this same selection one edge later. *)
Theorem wb_capture :
 Store.acc 41924%num w=[::is_zero (Store.acc 1297%num d) && ~~is_zero (Store.acc 42680%num d)].
Proof.
 have Step:=valid_step ex wb false.
 have [_ [Same [Trap _]]]:=control ex.
 cbn [DUTEventValidBindings.DUTEventValidBindings.reg DUTEventValidBindings.DUTEventValidBindings.source] in Step.
 rewrite Step Same Trap.
 case: (is_zero (Store.acc 1297%num d));
 case: ((~~ is_zero (Store.acc 42038%num d) || ~~ is_zero (Store.acc 42657%num d)) &&
   ~~ is_zero (Store.acc 41496%num d));reflexivity.
Qed.

Theorem wb_select :
 is_zero (Store.acc 1297%num d)=true ->
 ~~is_zero (Store.acc 41924%num w)= ~~is_zero (Store.acc 42680%num d).
Proof. move=>Core. rewrite wb_capture Core. by case:(is_zero (Store.acc 42680%num d)). Qed.

Theorem wb_normal :
 is_zero (Store.acc 1297%num d)=true ->
 ~~is_zero (Store.acc 41924%num w)=false ->
 is_zero (Store.acc 42680%num d)=true /\
 (is_zero (Store.acc 41496%num d)=false ->
   is_zero (Store.acc 42038%num d)=true /\ is_zero (Store.acc 42657%num d)=true).
Proof.
 move=>Core Delay. rewrite (wb_select Core) in Delay.
 have Clear:is_zero (Store.acc 42680%num d)=true.
 { case E:(is_zero (Store.acc 42680%num d));first reflexivity. rewrite E in Delay. discriminate Delay. }
 split;first exact Clear.
 have [_ [_ [Trap _]]]:=control ex. move=>Valid.
 rewrite Trap Valid in Clear.
 case E:(is_zero (Store.acc 42038%num d));case I:(is_zero (Store.acc 42657%num d));
   rewrite E I in Clear;try discriminate Clear;by split.
Qed.

Theorem wb_to_checker {p2 i2 s2} (obs:edge_view choices p2 s1 i2 s2) :
 Store.acc 8462%num (lane_store obs)=
 [::is_zero (Store.acc 1297%num w) && ~~is_zero (Store.acc 41924%num w)].
Proof.
 rewrite (event_valid ex wb obs) wb_capture.
 case:(is_zero (Store.acc 1297%num d));case:(is_zero (Store.acc 1297%num w));
 case:(is_zero (Store.acc 42680%num d));reflexivity.
Qed.
End WB.
Print Assumptions wb_capture.
Print Assumptions wb_select.
Print Assumptions wb_normal.
Print Assumptions wb_to_checker.
End IMCExceptionEventDelay.
