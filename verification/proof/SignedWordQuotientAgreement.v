From Coq Require Import ZArith Znumtheory Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Word32SignExtensionFacts ReferenceDIVOverflowCompatibility.
Module SignedWordQuotientAgreement.


Definition core left right:=if low 32 right==zeros 32 then ones 32 else low 32(sdivB(low 32 left)(low 32 right)).
Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(core left right).
Lemma abs_signed_value word:to_Zpos(absB word)=Z.abs(to_Z word).
Proof.
 rewrite /absB. case Sign:(msb word).
 - apply high1_1_to_Zpos_negB. by rewrite high1_msb Sign.
 - have Nonnegative:=@to_Zpos_ge0 word.
   have Signed:=@high1_0_to_Z word ltac:(by rewrite high1_msb Sign).
   rewrite Signed Z.abs_eq;[reflexivity|exact Nonnegative].
Qed.
Lemma absolute_widening word:
 to_Zpos(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word))=to_Zpos(absB(low 32 word)).
Proof. by rewrite !abs_signed_value /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate to_Z_sext. Qed.
Lemma unsigned_value left right:size right=size left ->
 to_Zpos(udivB' left right)=(if Z.eqb(to_Zpos right)0 then 2^Z.of_nat(size left)-1 else to_Zpos left/to_Zpos right)%Z.
Proof.
 move=>Same. case Zero:(Z.eqb(to_Zpos right)0).
 - have ZR:to_Zpos right=0%Z by apply Z.eqb_eq;exact Zero.
   have Word:=to_Zpos0 ZR. rewrite Word /udivB' udivB0 /= to_Zpos_ones. reflexivity.
 - have Nonzero:~~(right==zeros(size right)).
   { case E:(right==zeros(size right));last reflexivity.
     have Word:right=zeros(size right)by apply/eqP;exact E.
     have ZR:to_Zpos right=0%Z by rewrite Word to_Zpos_zeros.
     rewrite ZR Z.eqb_refl in Zero. discriminate Zero. }
   exact(@to_Zpos_udivB' left right Same Nonzero).
Qed.
Lemma low_unsigned_quotient left right:
 low 32(udivB'(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left))(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right)))=
 udivB'(absB(low 32 left))(absB(low 32 right)).
Proof.
 have AW:size(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left))=64%nat by rewrite size_absB NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width.
 have BW:size(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))=64%nat by rewrite size_absB NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width.
 have AS:size(absB(low 32 left))=32%nat by rewrite size_absB size_low.
 have BS:size(absB(low 32 right))=32%nat by rewrite size_absB size_low.
 have Wide:=@unsigned_value(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left))(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))ltac:(by rewrite AW BW).
 have Small:=@unsigned_value(absB(low 32 left))(absB(low 32 right))ltac:(by rewrite AS BS).
 apply to_Zpos_inj_ss;first by rewrite size_low /udivB' size_udivB AS.
 rewrite -to_Zpos_mod_pow2 Wide Small AW AS !absolute_widening.
 case Zero:(Z.eqb(to_Zpos(absB(low 32 right)))0).
 - vm_compute. reflexivity.
 - apply Z.mod_small.
   have Nonzero:to_Zpos(absB(low 32 right))<>0%Z by apply Z.eqb_neq;exact Zero.
   have A:=@to_Zpos_ge0(absB(low 32 left)).
   have B:=@to_Zpos_ge0(absB(low 32 right)).
   have Bound:=to_Zpos_bounded(absB(low 32 left)). rewrite AS in Bound.
   split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|nia]].
Qed.
Lemma low_negated word:size word=64%nat ->low 32(negB word)=negB(low 32 word).
Proof.
 move=>Width. apply to_Zpos_inj_ss;first by rewrite size_low size_negB size_low.
 rewrite -to_Zpos_mod_pow2 !to_Zpos_negB Width size_low -to_Zpos_mod_pow2.
 have Reduce:forall z,((z mod 2^64)mod 2^32=(z mod 2^32))%Z.
 { move=>z. symmetry. apply Zmod_div_mod;[vm_compute;reflexivity|vm_compute;reflexivity|].
   exists(2^32)%Z. vm_compute. reflexivity. }
 rewrite Reduce.
 have D:=Z.div_mod(to_Zpos word)(2^32)ltac:(vm_compute;discriminate).
 have Poly:(-(to_Zpos word mod 2^32)= -to_Zpos word+(to_Zpos word/2^32)*2^32)%Z by nia.
 rewrite Poly (Z.mod_add _ _ (2^32) ltac:(vm_compute;discriminate)). reflexivity.
Qed.
Lemma word_zero_test word:(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word==zeros 64)=(low 32 word==zeros 32).
Proof.
 have Low:low 32(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word)=low 32 word.
 { rewrite /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate /sext. exact(@low_size_cat 32 _ _ (size_low 32 _)). }
 case A:(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word==zeros 64);case B:(low 32 word==zeros 32);try reflexivity.
 - have Word:NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word=zeros 64 by apply/eqP;exact A.
   rewrite Word low_zeros in Low. rewrite -Low eqxx in B. discriminate B.
 - have Word:low 32 word=zeros 32 by apply/eqP;exact B.
   have Wide:NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word=zeros 64 by rewrite /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate Word;reflexivity.
   rewrite Wide eqxx in A. discriminate A.
Qed.
Lemma low_signed_quotient left right:
 low 32(sdivB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))=low 32(sdivB(low 32 left)(low 32 right)).
Proof.
 have LS:size(udivB'(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left))(absB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right)))=64%nat by rewrite /udivB' size_udivB size_absB NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width.
 have SS:size(udivB'(absB(low 32 left))(absB(low 32 right)))=32%nat by rewrite /udivB' size_udivB size_absB size_low.
 have Small:low 32(udivB'(absB(low 32 left))(absB(low 32 right)))=udivB'(absB(low 32 left))(absB(low 32 right))by rewrite -{1}SS low_size.
 have SmallNeg:low 32(negB(udivB'(absB(low 32 left))(absB(low 32 right))))=negB(udivB'(absB(low 32 left))(absB(low 32 right))).
 { have NS:size(negB(udivB'(absB(low 32 left))(absB(low 32 right))))=32%nat by rewrite size_negB SS.
   by rewrite -{1}NS low_size. }
 have MSBL:msb(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)=msb(low 32 left)by rewrite /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate msb_sext.
 have MSBR:msb(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right)=msb(low 32 right)by rewrite /NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate msb_sext.
 rewrite /sdivB MSBL MSBR.
 case Same:(msb(low 32 left)==msb(low 32 right)).
 - by rewrite low_unsigned_quotient Small.
 - by rewrite(@low_negated _ LS) low_unsigned_quotient SmallNeg.
Qed.
Theorem actual_word_quotient left right:
 NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(NutProof.ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.isa_calculate(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))=calculate left right.
Proof.
 have WideSize:size(sdivB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))=64%nat by rewrite size_sdivB NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.width.
 rewrite /NutProof.ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.isa_calculate !NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 word_zero_test /calculate /core.
 case Zero:(low 32 right==zeros 32).
 - vm_compute. reflexivity.
 - have Keep:low 64(sdivB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right))=sdivB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right)by rewrite -{1}WideSize low_size.
   rewrite Keep.
   change(sext 32(low 32(sdivB(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate left)(NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate right)))=sext 32(low 32(low 32(sdivB(low 32 left)(low 32 right))))).
   by rewrite low_signed_quotient(low_low _ (leqnn 32)).
Qed.
Print Assumptions actual_word_quotient.
End SignedWordQuotientAgreement.
