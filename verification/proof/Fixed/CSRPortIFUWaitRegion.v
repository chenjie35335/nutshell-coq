From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutFixed Require Import CSRPortIFUIncrement CSRPortIFUOffsets CSRPortIFUNextRegion.
Module CSRPortIFUWaitRegion.
Import CSRPortIFUOffsets.CSRPortIFUOffsets CSRPortIFUNextRegion.CSRPortIFUNextRegion.
Lemma algebra (a h k:Z):
 (0<=k<68719476736)%Z ->
 (a+k*8 = ((a+8)+h*8) mod 549755813888)%Z ->
 (2+k*8 = (10+h*8) mod 549755813888)%Z.
Proof.
 move=> K Eq.
 replace (10+h*8)%Z with ((a+8+h*8)+(2-a))%Z by ring.
 rewrite -Z.add_mod_idemp_l;last discriminate.
 rewrite -Eq Z.mod_small;lia.
Qed.
Lemma crossing (a b:bool) h:size h= 36 ->
 let n:=next ([::a;b;true]++h) in
 [::false;true;false]++region n =
 low 39 (LoFirrtl.addB_ext ([::false;true;true]++h) [::false;false;true]).
Proof.
 move=> W n.
 have L:low 3 n=[::a;false;false].
 { rewrite /n shift. rewrite (@low_size_cat _ _ _ (Logic.eq_refl 3 : size [::a;b;true]= 3)).
   by destruct a,b. }
 have K:size (region n)= 36 by rewrite /region size_extract.
 have Bound:(0<=to_Zpos (region n)<68719476736)%Z.
 { split;first exact (@to_Zpos_ge0 _).
   have H:=@to_Zpos_bounded (region n). rewrite K in H. exact H. }
 have Size:size n= 39 by rewrite /n /next size_low.
 have D:=CSRPortIFUIncrement.CSRPortIFUIncrement.split n Size.
 rewrite L in D. fold (region n) in D.
 have E:=f_equal to_Zpos D.
 rewrite (to_Zpos_cat [::a;false;false] (region n)) in E.
 apply to_Zpos_inj_ss;first by rewrite size_cat K size_low.
 rewrite to_Zpos_cat -(to_Zpos_mod_pow2 _ 39) LoFirrtl.to_Zpos_addB_ext to_Zpos_cat.
 unfold n at 1 in E. rewrite -(to_Zpos_mod_pow2 _ 39) LoFirrtl.to_Zpos_addB_ext to_Zpos_cat in E.
 change (2+to_Zpos (region n)*8=(6+to_Zpos h*8+4) mod 549755813888)%Z.
 replace (6+to_Zpos h*8+4)%Z with (10+to_Zpos h*8)%Z by ring.
 apply (algebra (to_Zpos [::a;false;false]) (to_Zpos h) (to_Zpos (region n)) Bound).
 symmetry.
 replace (to_Zpos [::a;false;false]+8+to_Zpos h*8)%Z with
   (to_Zpos [::a;b;true]+to_Zpos h*8+to_Zpos (delta ([::a;b;true]++h)))%Z.
 - exact E.
 have swap (x y z:Z):(x+y+z=x+z+y)%Z by ring.
 rewrite (swap (to_Zpos [::a;b;true]) _ _). by destruct a,b.
Qed.
Print Assumptions crossing.
End CSRPortIFUWaitRegion.
