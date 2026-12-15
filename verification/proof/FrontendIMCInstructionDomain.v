From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMInstructionDomain RVCInstructionPatterns DecoderMaskProjection.
Module FrontendIMCInstructionDomain.
(* RV64 integer C rows shared by the DUT and reference.  Row 28 is C.EBREAK:
   the reference source has no C.EBREAK execution handler, so it is not part
   of this ordinary, no-exception extension.  Floating-point and RV32-only
   encodings are absent.  Row 5 includes the reference's rd=0 C.NOP hints. *)
Definition c_rows:=iota 0 28 ++ [::29;30;31;32].
Definition rd_nonzero word:=extract 11 7 word != zeros 5.
Definition nzimm word:=cat(extract 6 2 word)(extract 12 12 word) != zeros 6.
(* These are exactly the extra legality checks in CExtension.scala for
   RV64.  Register and immediate checks distinguish reserved/hint encodings;
   they impose no restrictions on architectural register values. *)
Definition legal row word:=
 match row with
 | 0 => extract 12 5 word != zeros 8
 | 6 => rd_nonzero word && nzimm word
 | 7 | 8 | 24 | 25 | 26 | 29 => rd_nonzero word
 | 9 => nzimm word
 | 10 => rd_nonzero word && (extract 11 7 word != from_nat 5 2) && nzimm word
 | 11 | 12 => nzimm word
 | 23 => rd_nonzero word && nzimm word
 | 27 | 30 => rd_nonzero word && (extract 6 2 word != zeros 5)
 | _ => true
 end.
Definition c_word(word:bits):Prop:=exists row,List.In row c_rows /\
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row(low 32 word)=true /\legal row(low 32 word)=true.
Definition imc_word(word:bits):Prop:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word \/c_word word.
Definition domain choices initial whole:Prop:=forall id store,
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store ->FrontendIMInstructionDomain.FrontendIMInstructionDomain.frontend_enabled store ->
 imc_word(Store.acc 47213%num store).
Lemma c_word_low32 word:c_word(low 32 word)<->c_word word.
Proof. unfold c_word. rewrite(low_low _ (leqnn 32)). reflexivity. Qed.
Lemma imc_word_low32 word:imc_word(low 32 word)<->imc_word word.
Proof. unfold imc_word. rewrite FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_low32 c_word_low32. reflexivity. Qed.
Lemma imc_word_fit64 word:
 imc_word(LoCircuit.LoCircuit.fit(Fuint 64)word)<->imc_word word.
Proof.
 unfold imc_word. rewrite FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64.
 unfold c_word. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (low_low _ (Logic.eq_refl true:32<=64)). reflexivity.
Qed.
Theorem captured_imc choices initial whole id store:
 domain choices initial whole ->DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store ->
 imc_word(Store.acc 47213%num store).
Proof.
 move=>Domain Reached Capture. apply(Domain id store Reached).
 exact(DUTFrontendCaptureAssumeGate.DUTFrontendCaptureAssumeGate.actual_capture_gate choices id store Capture).
Qed.
Theorem im_word_included word:FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->imc_word word.
Proof. move=>IM;left;exact IM. Qed.
Theorem im_domain_included choices initial whole:
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->domain choices initial whole.
Proof. move=>Old id store Reach Gate. left;exact(Old id store Reach Gate). Qed.
Lemma c_low_certificate:
 all(fun row=>(low 2(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))==ones 2) &&
 (low 2(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))!=ones 2))c_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem c_word_low_two word:c_word word ->low 2 word != ones 2.
Proof.
 move=>[row[Member[Guard Legal]]].
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ c_low_certificate Member.
 move/andP:Cert=>[/eqP Mask Different].
 move/andP:Guard=>[/eqP Match _].
 have Low:=DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low 2 64 (low 32 word) _ _ (Logic.eq_refl true) Mask (esym Match).
 rewrite(low_low _ (Logic.eq_refl true:2<=32)) in Low.
 by rewrite Low.
Qed.
Lemma csr_low_certificate:
 all(fun r=>(low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)==ones 2) &&
 (low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)==ones 2))ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem compressed_software_csr_mask_false word r:
 c_word word ->List.In r ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows ->
 (ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r))=false.
Proof.
 move=>Compressed Member.
 have Different:=c_word_low_two word Compressed.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ csr_low_certificate Member.
 move/andP:Cert=>[/eqP Mask /eqP Literal].
 case Compare:(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r));last reflexivity.
 move/eqP:Compare=>Match.
 have Low:=f_equal (low 2) Match.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Mask
   (low_low _ (Logic.eq_refl true:2<=32)) Literal in Low.
 have One:=andB1(low 2 word).
 rewrite size_low in One. rewrite One in Low.
 by rewrite -Low eqxx in Different.
Qed.
Theorem software_csr_mask_false word r:
 imc_word word ->List.In r ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows ->
 (ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r))=false.
Proof.
 move=>[IM|Compressed] Member.
 - exact(FrontendIMInstructionDomain.FrontendIMInstructionDomain.software_csr_mask_false word r IM Member).
 - exact(compressed_software_csr_mask_false word r Compressed Member).
Qed.
Print Assumptions software_csr_mask_false.
End FrontendIMCInstructionDomain.
