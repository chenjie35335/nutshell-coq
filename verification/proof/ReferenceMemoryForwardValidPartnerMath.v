From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
Module ReferenceMemoryForwardValidPartnerMath.
Lemma nonzero_rd word : size word=5 -> word<>zeros 5 ->
 LoFirrtl.binop_bcmp Bneq word [::false]=[::true].
Proof.
 move=> Width Different.
 have NotEqual:(word==zeros 5)=false by apply/eqP.
 rewrite /LoFirrtl.binop_bcmp Width /= zext0.
 change ([:: ~~(word==zeros 5)]=[::true]).
 by rewrite NotEqual.
Qed.
Print Assumptions nonzero_rd.
End ReferenceMemoryForwardValidPartnerMath.
