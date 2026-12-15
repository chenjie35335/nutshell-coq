From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Word32SignExtensionFacts.
Module SLLWArithmeticFacts.

Definition unword left right:=low 64(LoFirrtl.ebinop_op Bdshl(Fuint 64)(Fuint 6)(low 64 left)(zext 1(low 5 right))).
Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.ebinop_op Bdshl(Fuint 32)(Fuint 5)(low 32 left)(low 5 right)).
Lemma low_cat_low m prefix word n:n<=m ->low n(prefix++low m word)=low n(prefix++word).
Proof.
 elim:prefix n=>[|bit prefix IH]n Bound.
 - exact(low_low word Bound).
 - case:n Bound=>[|n]Bound;first by rewrite !low0.
   change(low n.+1(bit::(prefix++low m word))=low n.+1(bit::(prefix++word))).
   rewrite !low_cons. f_equal. apply IH. exact(leq_trans(leqnSn n)Bound).
Qed.
Lemma low_zext_le n k word:n<=size word ->low n(zext k word)=low n word.
Proof. move=>Bound. rewrite -(@low_low(zext k word)n(size word)Bound)low_zext. reflexivity. Qed.
Lemma to_nat_low_take n word:to_nat(low n word)=to_nat(take n word).
Proof.
 change(to_nat(zext(n-size word)(take n word))=to_nat(take n word)).
 exact(to_nat_zext _ _).
Qed.
Theorem word_shift left right:NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(unword left right)=calculate left right.
Proof.
 unfold unword,calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate.
 rewrite(low_low _ (Logic.eq_refl true:32<=64)).
 cbn[LoFirrtl.ebinop_op]. rewrite !to_nat_zext.
 rewrite -(to_nat_low_take 5 right).
 have B64:32<=size(cat(zeros(to_nat(low 5 right)))(low 64 left))by rewrite size_cat size_zeros size_low;apply(leq_trans (Logic.eq_refl true:32<=64));apply leq_addl.
 have B32:32<=size(cat(zeros(to_nat(low 5 right)))(low 32 left))by rewrite size_cat size_zeros size_low;apply leq_addl.
 rewrite(low_zext_le 32 _ _ B64)(low_zext_le 32 _ _ B32).
 rewrite(low_cat_low 64 _ _ 32 Logic.eq_refl)(low_cat_low 32 _ _ 32 Logic.eq_refl). reflexivity.
Qed.
End SLLWArithmeticFacts.
