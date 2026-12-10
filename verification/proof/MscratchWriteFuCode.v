From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module MscratchWriteFuCode.
Lemma nonzero_transfer (a b:bool) : (a=true -> b=true) -> b=false -> a=false.
Proof.
 destruct a,b; cbn; move=> H Active; try discriminate; try reflexivity.
 have Bad:=H Logic.eq_refl. discriminate Bad.
Qed.
Lemma code3_from_active_comparison word : size word=3 ->
 is_zero (LoCircuit.LoCircuit.fit (Fuint 1)
 (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (Fuint 2) word [::true;true]))=false ->
 word=from_nat 3 3.
Proof.
 destruct word as [|a [|b [|c [|d rest]]]]; cbn [size]; move=> Width; try discriminate.
 destruct a,b,c; vm_compute; move=> Active; try discriminate; reflexivity.
Qed.
Print Assumptions code3_from_active_comparison.
End MscratchWriteFuCode.
