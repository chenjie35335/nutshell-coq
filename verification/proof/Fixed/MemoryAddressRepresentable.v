From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module MemoryAddressRepresentable.
(* The report keeps 39 bits.  This lemma also covers inputs of the wrong
   size, for which matching the 64-bit formatted result is impossible. *)
Definition extension (word:bits) :=
 if is_zero (extract 38 38 word) then zeros 25 else ones 25.
Lemma extension_width word : size (extension word) = 25.
Proof. unfold extension. case: (is_zero _); [apply size_zeros|apply size_ones]. Qed.
Theorem exact_format word :
 (low 64 (low 39 word ++ extension (low 39 word)) = word <->
  size word = 64 /\ high 25 word = extension word).
Proof.
 have Sign : extension (low 39 word) = extension word.
 { unfold extension, extract. by rewrite low_low. }
 have Width : size (low 39 word ++ extension word) = 64.
 { by rewrite size_cat size_low extension_width. }
 have Keep : low 64 (low 39 word ++ extension word) = low 39 word ++ extension word.
 { by rewrite -Width low_size. }
 rewrite Sign Keep. split.
 - move=> Eq. split.
   + exact (Logic.eq_trans (Logic.eq_sym (f_equal (@size bool) Eq)) Width).
   rewrite -{1}Eq. apply high_size_cat. apply extension_width.
 move=> [Size Upper]. rewrite -Upper. apply cat_low_high. exact (Logic.eq_sym Size).
Qed.
Print Assumptions exact_format.
End MemoryAddressRepresentable.
