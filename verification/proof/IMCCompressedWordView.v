From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendIMCLegalInstructionDomain DecoderMaskProjection.
Module IMCCompressedWordView.
Lemma im_low_certificate:
 all(fun row=>(low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 row)==ones 2)&&
 (low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 row)==ones 2))ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma im_low_two word:FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->low 2 word=ones 2.
Proof.
 move=>[row[Member Match]].
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ im_low_certificate Member.
 move/andP:Cert=>[/eqP Mask /eqP Literal].
 have Low:=f_equal(low 2)Match.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (Logic.eq_refl true:2<=32))Mask Literal in Low.
 have Keep:=andB1(low 2 word). rewrite size_low in Keep. by rewrite Keep in Low.
Qed.
Lemma actual_compressed word:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word word ->low 2 word!=ones 2 ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word word.
Proof.
 move=>[IM|Compressed] Low;last exact Compressed.
 rewrite(im_low_two word IM)eqxx in Low. discriminate Low.
Qed.
Lemma c_fit64 word:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(LoCircuit.LoCircuit.fit(Fuint 64)word)<->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word word.
Proof.
 unfold FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:16<=64)). reflexivity.
Qed.
End IMCCompressedWordView.
