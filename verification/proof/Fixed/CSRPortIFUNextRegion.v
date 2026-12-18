From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutFixed Require Import CSRPortIFUIncrement CSRPortIFUOffsets.
Module CSRPortIFUNextRegion.
Import CSRPortIFUOffsets.CSRPortIFUOffsets CSRPortIFUIncrement.CSRPortIFUIncrement.
Definition delta p:=if is_zero (extract 1 1 p) then [::false;false;true] else [::false;true].
Definition next p:=low 39 (LoFirrtl.addB_ext p (delta p)).
Lemma region_high l h:size l= 3 ->size h= 36 ->region (l++h)=h.
Proof.
 move=> L H. change (high 36 (low 39 (l++h))=h).
 have Full:size (l++h)= 39 by rewrite size_cat L H.
 by rewrite -Full low_size (@high_size_cat _ _ _ H).
Qed.
Lemma shift p:low 3 (next p)=low 3 (LoFirrtl.addB_ext (low 3 p) (delta p)).
Proof.
 unfold next. rewrite (low_low _ (Logic.eq_refl true:3<=39)).
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!(to_Zpos_mod_pow2 _ 3) !LoFirrtl.to_Zpos_addB_ext -(to_Zpos_mod_pow2 _ 3).
 by rewrite Z.add_mod_idemp_l;last discriminate.
Qed.
Lemma forced p:size p= 39 -> extract 2 0 (next p)=[::false;false;true] ->region (next p)=region p.
Proof.
 move=> W. have Eq:=CSRPortIFUIncrement.CSRPortIFUIncrement.split p W.
 have H:size (region p)= 36 by rewrite /region size_extract.
 fold (region p) in Eq. rewrite Eq. clear Eq W.
 move:(region p) H=> h H.
 have L:size (low 3 p)= 3 by rewrite size_low.
 move:(low 3 p) L=> [|a [|b [|c [|d tl]]]] L;try discriminate L.
 move=> Off.
 have Selected:c=false.
 { rewrite -(@low_as_extract 3 _ Logic.eq_refl) shift in Off.
   have Tiny:low 3 ([::a;b;c]++h)=[::a;b;c] by rewrite (@low_size_cat _ _ _ L).
   rewrite Tiny in Off. move:Off. destruct a,b,c;first [reflexivity|discriminate]. }
 subst c.
 have S:next ([::a;b;false]++h)=low 3 (LoFirrtl.addB_ext [::a;b;false]
   (delta ([::a;b;false]++h)))++h.
 { apply no_carry;try reflexivity;first exact H. by destruct a,b;vm_compute. }
 by rewrite S !region_high // size_low.
Qed.
Print Assumptions forced.
End CSRPortIFUNextRegion.
