From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module RFJointAlignMath.
Definition pad b:=LoCircuit.LoCircuit.fit (Fuint 1) [::b].
Lemma valid (v a b c:bool):
 ([::v]=[::true] -> pad (v && ~~b && ~~c && ~~a)=[::false] ->
  pad (v && (b || c) && ~~a)=[::false] -> [::a]=[::true]) /\
 ([::a]=[::true] -> pad (v && ~~b && ~~c && ~~a)=[::false] /\ pad (v && (b || c) && ~~a)=[::false]).
Proof.
 destruct v,a,b,c;vm_compute;split;intros;try discriminate;try reflexivity;split;reflexivity.
Qed.
End RFJointAlignMath.
