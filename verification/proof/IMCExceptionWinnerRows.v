From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExceptionWinningCause IMCExceptionSystemWinners IMCExceptionReferenceOriginWinning.
Module IMCExceptionWinnerRows.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionWinningCause.IMCExceptionWinningCause.
Local Opaque TE.vtyp Store.acc.
Definition kind (i:instruction) := match i with
 | EBREAK=>breakpoint | ECALL=>machine_call
 | SH|SW|SD=>store_misaligned | LH|LHU|LW|LWU|LD=>load_misaligned end.
Lemma stage i : priority_index i=index (kind i).
Proof. by destruct i. Qed.

Section Pair.
Context {choices p q older i s later j t}
 (ex:edge_view choices p older i s)
 (obs:edge_view choices q later j t).
Local Notation r := (lane_store obs).
Local Notation d := (lane_store ex).
(* This result only needs the WB owner's decoded row and event
   condition. It covers all eight ordinary memory rows and both
   ordinary system rows. *)
Theorem winner op :
 dut_selected ex (priority_index op) ->
 Store.acc 9626%num r=[::true;true] -> is_zero (Store.acc 9772%num r)=false ->
 is_zero (Store.acc (key op) r)=false -> event_condition op r ->
 winning ex obs (kind op).
Proof.
 move=>D Mode Valid Key Cond.
 have R:=reference_selected obs op Mode Valid Key Cond.
 unfold reference_guard in R. rewrite (stage op) in D,R.
 exact(join ex obs (kind op) D R).
Qed.

Theorem observed_code op :
 dut_selected ex (priority_index op) ->
 Store.acc 9626%num r=[::true;true] -> is_zero (Store.acc 9772%num r)=false ->
 is_zero (Store.acc (key op) r)=false -> event_condition op r ->
 is_zero (Store.acc 14872%num r)=true -> Store.acc 14551%num r=from_nat 8 64 ->
 zext 60 (low 4 (Store.acc 42652%num d))=Store.acc 8912%num r /\
 Store.acc 14917%num r=from_nat 6 (number (kind op)).
Proof.
 move=>D Mode Valid Key Cond Machine XLEN.
 have Both:=winner op D Mode Valid Key Cond.
 have Event:is_zero (Store.acc 14810%num r)=false by rewrite (owner_raises obs op Valid Key Cond).
 exact(agreement ex obs (kind op) Valid Event Machine XLEN Both).
Qed.
End Pair.
End IMCExceptionWinnerRows.
