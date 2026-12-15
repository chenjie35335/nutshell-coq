From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTSub64Cone.
From NutProof Require Word32SignExtensionFacts.
Module SUBWArithmeticFacts.

Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(subB(low 32 left)(low 32 right)).
Lemma low32_sub left right:
 low 32(LoFirrtl.subB_ext(low 32 left)(low 32 right))=subB(low 32 left)(low 32 right).
Proof.
 unfold LoFirrtl.subB_ext. rewrite !size_low maxnn.
 change(low 32(subB(zext 1(low 32 left))(zext 1(low 32 right)))=subB(low 32 left)(low 32 right)).
 have BL:32<=size(zext 1(low 32 left))by rewrite size_zext size_low.
 have BR:32<=size(zext 1(low 32 right))by rewrite size_zext size_low.
 rewrite(low_subB BL BR).
 have KL:low 32(zext 1(low 32 left))=low 32 left by rewrite -{1}(size_low 32 left)low_zext.
 have KR:low 32(zext 1(low 32 right))=low 32 right by rewrite -{1}(size_low 32 right)low_zext.
 by rewrite KL KR.
Qed.
Lemma low32_result left right:size right=64 ->
 low 32(dut_sub64_result65 left right)=subB(low 32 left)(low 32 right).
Proof.
 move=>Right.
 have Width:size(low 32 left)=size(low 32 right)by rewrite !size_low.
 apply to_Zpos_inj_ss;first by rewrite size_low size_subB !size_low ?minnn.
 rewrite /dut_sub64_result65(low_low _ (Logic.eq_refl true:32<=65))
 -(@to_Zpos_mod_pow2(LoFirrtl.addB_ext(LoFirrtl.addB_ext left(invB right))[::true])32)
 !LoFirrtl.to_Zpos_addB_ext to_Zpos_invB(to_Zpos_subB' Width)size_low
 -(@to_Zpos_mod_pow2 left 32)-(@to_Zpos_mod_pow2 right 32)-Zminus_mod.
 change(((to_Zpos left+to_Zneg right)+1)mod 2^32=(to_Zpos left-to_Zpos right)mod 2^32)%Z.
 have Complement:=to_Zpos_add_to_Zneg right. rewrite Right in Complement.
 have Power:(2^64= 2^32*2^32)%Z by reflexivity.
 have Equal:((to_Zpos left+to_Zneg right)+1=(to_Zpos left-to_Zpos right)+(2^32)*(2^32))%Z.
 { rewrite Power in Complement. lia. }
 rewrite Equal Z.mod_add;[reflexivity|discriminate].
Qed.
Theorem dut_result left right:size right=64 ->NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(dut_sub64_result65 left right)=calculate left right.
Proof.
 move=>Right. unfold calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate. rewrite(low32_result left right Right).
 have Width:size(subB(low 32 left)(low 32 right))=32 by rewrite size_subB !size_low minnn.
 have Low:=low_size(subB(low 32 left)(low 32 right)). rewrite Width in Low.
 by rewrite Low.
Qed.
End SUBWArithmeticFacts.
