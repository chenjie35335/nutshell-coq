From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutProof Require JALRNormalizedTargetArithmetic JALRRawLowTargetCompatibility ReferenceRFStandardSourceLeaves.
Module CRegisterJumpTargetArithmetic.


Lemma add_zero_low n word:low n(LoFirrtl.addB_ext word(zeros 64))=low n word.
Proof.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!to_Zpos_mod_pow2 LoFirrtl.to_Zpos_addB_ext to_Zpos_zeros Z.add_0_r. reflexivity.
Qed.
Lemma normalized_target word:
 NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39(low 39(LoFirrtl.addB_ext word(zeros 64)))=low 39([::false]++extract 63 1 word).
Proof.
 rewrite add_zero_low NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39_low39 NutProof.JALRNormalizedTargetArithmetic.JALRNormalizedTargetArithmetic.clear39_low64.
 rewrite -(NutProof.ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 63 1 64 word (erefl true)) JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.cleared_extract. reflexivity.
Qed.
Print Assumptions add_zero_low.
Print Assumptions normalized_target.
End CRegisterJumpTargetArithmetic.
