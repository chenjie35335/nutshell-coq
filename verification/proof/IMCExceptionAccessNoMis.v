From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCExceptionInactiveLSU IMCExceptionMisalignmentWires.
Module IMCExceptionAccessNoMis.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Local Opaque Store.acc TE.vtyp.

Theorem csr_dispatch {choices p previous inputs states} (ex:edge_view choices p previous inputs states) :
 let d:=lane_store ex in
 Store.acc 44938%num d=zeros 3 ->
 Store.acc 41573%num d=[::Store.acc 7967%num d == from_nat 3 1] ->
 Store.acc 7967%num d=from_nat 3 3 ->
 is_zero(Store.acc 43598%num d)=true.
Proof.
 move=>d Idle Port Unit.
 have [Load Store]:=IMCExceptionInactiveLSU.IMCExceptionInactiveLSU.inactive
   ex Idle ltac:(by rewrite Port Unit).
 by rewrite /d (IMCExceptionMisalignmentWires.IMCExceptionMisalignmentWires.source_bits ex) Store Load.
Qed.
End IMCExceptionAccessNoMis.
