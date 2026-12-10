From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module MUL64Arithmetic.
Definition calculate left right:=low 64(full_mul(low 64 left)(low 64 right)).
Lemma signed_fit_exact width word:size word=width ->LoCircuit.LoCircuit.fit(Fsint width)word=word.
Proof. move=>Size. rewrite /LoCircuit.LoCircuit.fit /= Size subnn sext0 -Size take_size. reflexivity. Qed.
Lemma signed_fit_size width word:size(LoCircuit.LoCircuit.fit(Fsint width)word)=width.
Proof.
 rewrite /LoCircuit.LoCircuit.fit /= size_take size_sext.
 case Bound:(size word<=width).
 - by rewrite(subnKC Bound)ltnn.
 - have Le:width<=size word.
   { apply ltnW. by rewrite ltnNge Bound. }
   have Zero:width-size word=0 by apply/eqP;rewrite subn_eq0 Le.
   by rewrite Zero addn0 ltnNge Bound.
Qed.
Lemma signed_product_low64_value left right:
 size left=65 ->size right=65 ->
 to_Zpos(low 64(LoFirrtl.Sfull_mul left right))=
 ((to_Zpos(low 64 left)*to_Zpos(low 64 right))mod 2^64)%Z.
Proof.
 move=>LS RS.
 have LB:64<=size left by rewrite LS.
 have RB:64<=size right by rewrite RS.
 have PB:64<=size(LoFirrtl.Sfull_mul left right)by rewrite LoFirrtl.size_Sfull_mul LS RS.
 rewrite -(@to_Z_mod_pow2 _ _ PB) LoFirrtl.to_Z_Sfull_mul.
 rewrite Z.mul_mod;last discriminate.
 rewrite(@to_Z_mod_pow2 _ _ LB)(@to_Z_mod_pow2 _ _ RB). reflexivity.
Qed.
Theorem signed_product_low64 left right:
 size left=65 ->size right=65 ->
 low 64(LoFirrtl.Sfull_mul left right)=calculate left right.
Proof.
 move=>LS RS. apply to_Zpos_inj_ss;first by rewrite /calculate !size_low.
 rewrite(@signed_product_low64_value left right LS RS)/calculate.
 rewrite -(@to_Zpos_mod_pow2 (full_mul(low 64 left)(low 64 right))64) to_Zpos_full_mul. reflexivity.
Qed.
Print Assumptions signed_product_low64.
End MUL64Arithmetic.
