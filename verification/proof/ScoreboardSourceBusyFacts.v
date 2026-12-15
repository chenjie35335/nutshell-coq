From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
Module ScoreboardSourceBusyFacts.


Lemma nth_rcons_false (word:bits) index :
 nth false (rcons word false) index = nth false word index.
Proof.
 elim: word index => [|bit tail IH] index.
 - case: index => [|index]; first reflexivity.
   by rewrite /= !nth_nil.
 - case: index => [|index]; first reflexivity.
   exact (IH index).
Qed.
Lemma nth_shrB1 (word:bits) index :
 nth false (shrB1 word) index = nth false word index.+1.
Proof.
 case: word => [|bit tail].
 - change (nth false [::] index = nth false [::] index.+1).
   by rewrite !nth_nil.
 - change (nth false (rcons tail false) index = nth false tail index).
   exact (nth_rcons_false tail index).
Qed.
Lemma nth_shrB (word:bits) amount index :
 nth false (shrB amount word) index = nth false word (amount + index).
Proof.
 elim: amount index => [|amount IH] index; first reflexivity.
 change (nth false (shrB1 (shrB amount word)) index = nth false word (amount.+1 + index)).
 by rewrite nth_shrB1 IH addnS addSn.
Qed.
Lemma lsb_as_nth (word:bits) : lsb word = nth false word 0.
Proof. by case: word. Qed.
(* Truncating or zero-extending a shifted word to 32 bits preserves bit 0.
   Hence this equation needs no width premise on the original busy storage. *)
Lemma busy_read_value (busy source:bits) :
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (shrB (to_nat source) busy))) =
 [::nth false busy (to_nat source)].
Proof.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ (size_extract 0 0 _)).
 rewrite extract_lsb NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low lsb_low; last reflexivity.
 by rewrite lsb_as_nth nth_shrB addn0.
Qed.
Print Assumptions busy_read_value.
End ScoreboardSourceBusyFacts.
