From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
Module CSRPortIFUIncrement.
Lemma no_carry l h delta short:
 size l= 3 -> size h= 36 ->
 to_Zpos delta=to_Zpos short ->
 (to_Zpos l+to_Zpos delta<8)%Z ->
 low 39 (LoFirrtl.addB_ext (l++h) delta)=low 3 (LoFirrtl.addB_ext l short) ++ h.
Proof.
 move=> L H Same Bound.
 apply to_Zpos_inj_ss;first by rewrite size_low size_cat size_low H.
 rewrite (to_Zpos_cat (low 3 (LoFirrtl.addB_ext l short)) h) size_low -(to_Zpos_mod_pow2 _ 39) LoFirrtl.to_Zpos_addB_ext (to_Zpos_cat l h) L
   -(to_Zpos_mod_pow2 _ 3) LoFirrtl.to_Zpos_addB_ext -Same.
 have P:=@to_Zpos_ge0 l. have D:=@to_Zpos_ge0 delta.
 have Q:=@to_Zpos_bounded h. rewrite H in Q. have R:=@to_Zpos_ge0 h.
 change (((to_Zpos l + to_Zpos h*8) + to_Zpos delta) mod 549755813888 =
   (to_Zpos l + to_Zpos delta) mod 8 + to_Zpos h*8)%Z.
 change (to_Zpos h < 68719476736)%Z in Q.
 rewrite !Z.mod_small;lia.
Qed.
Lemma split x:size x= 39 ->
 x= low 3 x ++ extract 38 3 x.
Proof.
 move=> Width.
 change (x=low 3 x ++ high 36 (low 39 x)).
 have Same:low 39 x=x by rewrite -Width low_size.
 rewrite Same. symmetry. apply cat_low_high. by rewrite Width.
Qed.
Lemma inc2 (a b c:bool) h:size h= 36 ->b=false ->
 low 39 (LoFirrtl.addB_ext ([::a;b;c]++h) [::false;true])=
 low 3 (LoFirrtl.addB_ext [::a;b;c] [::false;true;false])++h.
Proof.
 move=> H ->. apply no_carry;try reflexivity;first exact H.
 by destruct a,c;vm_compute.
Qed.
Lemma inc4 (a b:bool) h:size h= 36 ->
 low 39 (LoFirrtl.addB_ext ([::a;b;false]++h) [::false;false;true])=
 low 3 (LoFirrtl.addB_ext [::a;b;false] [::false;false;true])++h.
Proof.
 move=> H. apply no_carry;try reflexivity;first exact H.
 by destruct a,b;vm_compute.
Qed.
Print Assumptions no_carry.
End CSRPortIFUIncrement.
