From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
Module SevenBitProjection.
Lemma low7_fields word : low 7 word=[::nth false word 0;nth false word 1;nth false word 2;nth false word 3;nth false word 4;nth false word 5;nth false word 6].
Proof. destruct word as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 tail]]]]]]]; by rewrite ?low_cons ?low_nil ?low0. Qed.
Lemma fit7_bit5_clear word : nth false (LoCircuit.LoCircuit.fit(Fuint 7)word) 5=false ->
 exists b0 b1 b2 b3 b4 b6,LoCircuit.LoCircuit.fit(Fuint 7)word=[::b0;b1;b2;b3;b4;false;b6].
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low7_fields.
 cbn. intros Clear.
 exists (nth false word 0),(nth false word 1),(nth false word 2),(nth false word 3),(nth false word 4),(nth false word 6).
 by rewrite Clear.
Qed.
Print Assumptions fit7_bit5_clear.
End SevenBitProjection.
