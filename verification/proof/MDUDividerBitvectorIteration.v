From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
Module MDUDividerBitvectorIteration.
Definition reduced_word width high divisor:=
 low width(if leB divisor high then subB high divisor else high).
Theorem reduced_value width high divisor:
 size high=size divisor ->
 (0<to_Zpos divisor<=2^Z.of_nat width)%Z ->
 (to_Zpos high<2*to_Zpos divisor)%Z ->
 to_Zpos(reduced_word width high divisor)=
 (to_Zpos high-to_Zpos divisor*(if leB divisor high then 1 else 0))%Z.
Proof.
 move=>Width Divisor Bound.
 have High:=to_Zpos_bounded high.
 have Nonnegative:=@to_Zpos_ge0 high.
 have Compare:=to_Zpos_leB_eqn(Logic.eq_sym Width).
 rewrite /reduced_word -to_Zpos_mod_pow2.
 case Enough:(leB divisor high).
 - rewrite Enough in Compare. symmetry in Compare. apply Z.leb_le in Compare.
   rewrite(to_Zpos_subB' Width).
   have SubBound:(0<=to_Zpos high-to_Zpos divisor<2^Z.of_nat(size high))%Z by lia.
   rewrite(Z.mod_small _ _ SubBound).
   rewrite Z.mod_small;last nia. ring.
 - rewrite Enough in Compare. symmetry in Compare. apply Z.leb_gt in Compare.
   rewrite Z.mod_small;last lia. ring.
Qed.
Definition compute_word width high low_word divisor:=
 let digit:=leB divisor high in
 [::digit]++low_word++reduced_word width high divisor.
Theorem compute_value width high low_word divisor:
 size high=size divisor ->size low_word=width ->
 (0<to_Zpos divisor<=2^Z.of_nat width)%Z ->
 (to_Zpos high<2*to_Zpos divisor)%Z ->
 to_Zpos(compute_word width high low_word divisor)=
 (2*(to_Zpos high*2^Z.of_nat width+to_Zpos low_word)-
 (2*2^Z.of_nat width*to_Zpos divisor-1)*(if leB divisor high then 1 else 0))%Z.
Proof.
 move=>Width LowWidth Divisor Bound.
 rewrite /compute_word to_Zpos_cat to_Zpos_cat LowWidth(reduced_value width high divisor Width Divisor Bound).
 have BitValue:forall bit,to_Zpos[::bit]=(if bit then 1 else 0)%Z by move=>bit;destruct bit;reflexivity.
 have BitSize:forall bit,size[::bit]= 1 by reflexivity.
 rewrite BitValue BitSize.
 have OnePower:(2^Z.of_nat 1)%Z= 2%Z by reflexivity.
 rewrite OnePower.
 destruct(leB divisor high);ring.
Qed.
Lemma extended_low_subtract high divisor:
 size high= 65 ->size divisor= 64 ->
 low 64(LoFirrtl.subB_ext high divisor)=low 64(subB high(zext 1 divisor)).
Proof.
 move=>High Divisor.
 rewrite /LoFirrtl.subB_ext High Divisor.
 change(low 64(subB(zext 1 high)(zext 2 divisor))=low 64(subB high(zext 1 divisor))).
 have H0:64<=size high by rewrite High.
 have H1:64<=size(zext 1 high)by rewrite size_zext High.
 have D1:64<=size(zext 1 divisor)by rewrite size_zext Divisor.
 have D2:64<=size(zext 2 divisor)by rewrite size_zext Divisor.
 rewrite(low_subB H1 D2)(low_subB H0 D1).
 rewrite(elimT eqP(@low_zext_low 64 1 high H0))
 (elimT eqP(@low_zext_low 64 2 divisor ltac:(by rewrite Divisor)))
 (elimT eqP(@low_zext_low 64 1 divisor ltac:(by rewrite Divisor))). reflexivity.
Qed.
Print Assumptions extended_low_subtract.
Print Assumptions reduced_value.
Print Assumptions compute_value.
End MDUDividerBitvectorIteration.
