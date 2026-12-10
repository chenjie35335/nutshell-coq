From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module ReferenceDIVOverflowCompatibility.
(* The actual constant is +2^31, represented without a unary nat literal.
   Linking this pure guard to actual nodes 23170/23169 remains a separate
   obligation; no reachable execution or original assertion is claimed here. *)
Definition erroneous_minimum:bits:=zext 32(zeros 31++[::true]).
Definition exceptional_pair left right:bool:=
 (low 64 left==erroneous_minimum)&&(low 64 right==ones 64).
Definition isa_calculate left right:=
 if low 64 right==zeros 64 then ones 64
 else low 64(sdivB(low 64 left)(low 64 right)).
Definition reference_calculate left right:=
 if low 64 right==zeros 64 then ones 64
 else if exceptional_pair left right then erroneous_minimum
 else low 64(sdivB(low 64 left)(low 64 right)).
Lemma constant_width:size erroneous_minimum=64.
Proof. by rewrite /erroneous_minimum size_zext size_cat size_zeros. Qed.
Theorem outside_exact_pair left right:
 exceptional_pair left right=false ->
 reference_calculate left right=isa_calculate left right.
Proof.
 move=>Outside. by rewrite /reference_calculate /isa_calculate Outside.
Qed.
Theorem pair_test_exact left right:
 exceptional_pair left right=true <->
 low 64 left=erroneous_minimum /\low 64 right=ones 64.
Proof.
 rewrite /exceptional_pair. split.
 - move/andP=>[/eqP Left /eqP Right]. exact(conj Left Right).
 - move=>[Left Right]. by rewrite Left Right !eqxx.
Qed.
Theorem compatibility_from_pair_exclusion left right:
 ~(low 64 left=erroneous_minimum /\low 64 right=ones 64) ->
 reference_calculate left right=isa_calculate left right.
Proof.
 move=>Outside. apply outside_exact_pair.
 case Test:(exceptional_pair left right);last reflexivity.
 exfalso. exact(Outside((proj1(pair_test_exact left right))Test)).
Qed.
Print Assumptions outside_exact_pair.
Print Assumptions pair_test_exact.
Print Assumptions compatibility_from_pair_exclusion.
End ReferenceDIVOverflowCompatibility.
