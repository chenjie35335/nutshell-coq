From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
Module MULHighArithmetic.
Definition signed64 left right:=extract 127 64(LoFirrtl.Sfull_mul(low 64 left)(low 64 right)).
Lemma sign_extended_product left right:
 size left=64 ->size right=64 ->
 low 128(LoFirrtl.Sfull_mul(sext 1 left)(sext 1 right))=LoFirrtl.Sfull_mul left right.
Proof.
 move=>LS RS.
 have B0:128<=size(LoFirrtl.Sfull_mul(sext 1 left)(sext 1 right)) by rewrite LoFirrtl.size_Sfull_mul !size_sext LS RS.
 have B1:128<=size(LoFirrtl.Sfull_mul left right) by rewrite LoFirrtl.size_Sfull_mul LS RS.
 have Width:size(LoFirrtl.Sfull_mul left right) = 128 by rewrite LoFirrtl.size_Sfull_mul LS RS.
 rewrite -{1}(low_size(LoFirrtl.Sfull_mul left right)) Width.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Z_mod_pow2 _ _ B0) -(@to_Z_mod_pow2 _ _ B1) !LoFirrtl.to_Z_Sfull_mul !to_Z_sext. reflexivity.
Qed.
Lemma mixed_extended_product left right:
 size left=64 ->size right=64 ->
 low 128(LoFirrtl.Sfull_mul(sext 1 left)(zext 1 right))=low 128(LoFirrtl.Sfull_mul left(zext 1 right)).
Proof.
 move=>LS RS.
 have B0:128<=size(LoFirrtl.Sfull_mul(sext 1 left)(zext 1 right)) by rewrite LoFirrtl.size_Sfull_mul size_sext size_zext LS RS.
 have B1:128<=size(LoFirrtl.Sfull_mul left(zext 1 right)) by rewrite LoFirrtl.size_Sfull_mul size_zext LS RS.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Z_mod_pow2 _ _ B0) -(@to_Z_mod_pow2 _ _ B1) !LoFirrtl.to_Z_Sfull_mul to_Z_sext. reflexivity.
Qed.
Lemma unsigned_extended_product left right:
 size left=64 ->size right=64 ->
 low 128(LoFirrtl.Sfull_mul(zext 1 left)(zext 1 right))=full_mul left right.
Proof.
 move=>LS RS.
 have B0:128<=size(LoFirrtl.Sfull_mul(zext 1 left)(zext 1 right)) by rewrite LoFirrtl.size_Sfull_mul !size_zext LS RS.
 have Width:size(full_mul left right) = 128 by rewrite size_full_mul LS RS.
 rewrite -{1}(low_size(full_mul left right)) Width.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -(@to_Z_mod_pow2 _ _ B0) -(@to_Zpos_mod_pow2 (full_mul left right)128) LoFirrtl.to_Z_Sfull_mul (@to_Z_zext left 1 Logic.eq_refl)(@to_Z_zext right 1 Logic.eq_refl) to_Zpos_full_mul;reflexivity.
Qed.
Print Assumptions sign_extended_product.
Print Assumptions mixed_extended_product.
Print Assumptions unsigned_extended_product.
End MULHighArithmetic.
