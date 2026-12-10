From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
Module SignedWordOverflowConstant.
Definition min_word:=zeros 31++[::true].
Lemma minimum_negates_to_itself:negB min_word=min_word.
Proof. vm_compute. reflexivity. Qed.
Lemma minimum_width:size min_word=32.
Proof. by rewrite /min_word size_cat size_zeros. Qed.
Lemma minimum_signed_value:to_Z min_word=(-2147483648)%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma minus_one_signed_value:to_Z(ones 32)=(-1)%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions minimum_negates_to_itself.
Print Assumptions minimum_signed_value.
End SignedWordOverflowConstant.
