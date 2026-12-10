From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
Module UIntComparisonZero.
Definition equal_unsigned (a b:bits) := zext(maxn(size a)(size b)-size a)a == zext(maxn(size a)(size b)-size b)b.
Lemma zext_zero_test n word : is_zero(zext n word)=is_zero word.
Proof. by rewrite /zext is_zero_cat (zeros_is_zero n) andbT. Qed.
Lemma equality_preserves_zero a b : equal_unsigned a b=true -> is_zero a=is_zero b.
Proof.
 move=> /eqP Equal. have E:=congr1 is_zero Equal.
 by rewrite !zext_zero_test in E.
Qed.
Lemma zero_literal_selected word : equal_unsigned [::false] word=true -> is_zero word=true.
Proof. move=> Equal. have E:=equality_preserves_zero _ _ Equal. symmetry. exact E. Qed.
Lemma nonzero_literal_excluded literal word : is_zero literal=false -> is_zero word=true -> equal_unsigned literal word=false.
Proof.
 move=> Nonzero Zero. case Selected:(equal_unsigned literal word);last reflexivity.
 have E:=equality_preserves_zero _ _ Selected. rewrite Nonzero Zero in E. discriminate E.
Qed.
Lemma unsigned_comparison m n a b :
 LoFirrtl.ebinop_op(Bcomp Beq)(Fuint m)(Fuint n)a b=[::equal_unsigned a b].
Proof. reflexivity. Qed.
Print Assumptions equality_preserves_zero.
Print Assumptions nonzero_literal_excluded.
End UIntComparisonZero.
