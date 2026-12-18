From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module TLBHitBoolMath.
Lemma bit_live b:~~is_zero[::b]=b.
Proof. destruct b;reflexivity. Qed.
Lemma selected_valid b0 b1 b2 b3 v0 v1 v2 v3:
 (b0 || b1 || b2 || b3)=true ->
 (b0=true ->v0=true) ->(b1=true ->v1=true) ->(b2=true ->v2=true) ->(b3=true ->v3=true) ->
 ((b0 && v0)||(b1 && v1)||(b2 && v2)||(b3 && v3))=true.
Proof. destruct b0,b1,b2,b3,v0,v1,v2,v3; simpl;intuition discriminate. Qed.
Print Assumptions selected_valid.
End TLBHitBoolMath.
