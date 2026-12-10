From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module ALUComparisonMath.
Lemma signed_from_unsigned left right:
 size left=size right ->
 xorb(xorb(msb left)(msb right))(ltB left right)=sltB left right.
Proof.
 move=>Width. case Left:(msb left);case Right:(msb right).
 - have Same:msb left==msb right by rewrite Left Right.
   by rewrite /= (ltB_sltB_same Width Same).
 - have Unsigned:ltB left right=false.
   { case Compare:(ltB left right);last reflexivity.
     have Clear:=msb_ltB Width Right Compare. rewrite Left in Clear. discriminate Clear. }
   have Signed:=sltB_diff Left Right.
   by rewrite Unsigned Signed.
 - have Unsigned:ltB left right=true.
   { case Compare:(ltB left right);first reflexivity.
     have Reverse:leB right left by rewrite(leBNlt(Logic.eq_sym Width))Compare.
     have Clear:=msb_leB(Logic.eq_sym Width)Left Reverse.
     rewrite Right in Clear. discriminate Clear. }
   have Signed:sltB left right=false.
   { rewrite /sltB /msb in Left Right|-*. by rewrite Left Right. }
   by rewrite Unsigned Signed.
 - have Same:msb left==msb right by rewrite Left Right.
   by rewrite /= (ltB_sltB_same Width Same).
Qed.
Lemma complement_subtract_carry left right:
 ~~(adcB true left(invB right)).1=borrow_subB left right.
Proof.
 rewrite adcB_fst_sbbB /= invB_involutive negbK. reflexivity.
Qed.
Theorem unsigned_from_subtract_carry left right:
 size left=size right ->
 ~~(adcB true left(invB right)).1=(to_Zpos left <?to_Zpos right)%Z.
Proof.
 move=>Width. rewrite complement_subtract_carry -(ltB_equiv_borrow_subB Width).
 exact(to_Zpos_ltB_eqn left right).
Qed.
Theorem signed_from_subtract_carry left right:
 size left=size right ->
 xorb(xorb(msb left)(msb right))(~~(adcB true left(invB right)).1)=
 (to_Z left <?to_Z right)%Z.
Proof.
 move=>Width. rewrite complement_subtract_carry -(ltB_equiv_borrow_subB Width)
 (signed_from_unsigned left right Width). exact(to_Z_sltB_eqn Width).
Qed.
End ALUComparisonMath.
