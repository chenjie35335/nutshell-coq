From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCInstructionDomain DUTBitwiseFunctionSelection ReferenceRFStandardSourceLeaves FrontendIMInstructionDomain RVCInstructionPatterns DecoderMaskProjection.
Module FrontendIMCLegalInstructionDomain.
(* Selected specification: RISC-V C v2.0, RV64 integer forms (20191213,
   also published unchanged in the 20240411 manual). HINT and C.EBREAK
   encodings are legal frontend occurrences even when later canceled.
   Only the low sixteen bits participate in compressed legality. *)
Definition c_rows:=iota 0 33.
Definition rd_nonzero word:=extract 11 7 word != zeros 5.
Definition nzimm word:=cat(extract 6 2 word)(extract 12 12 word) != zeros 6.
Definition legal row word:=match row with
 |0=>extract 12 5 word != zeros 8
 |7|24|25|26|29=>rd_nonzero word
 |9|10=>nzimm word
 |_=>true end.
Definition hint row word:=match row with
 |5=>nzimm word
 |6|11|12=> ~~nzimm word
 |8|10|27|30=> ~~rd_nonzero word
 |23=>(~~rd_nonzero word)||(~~nzimm word)
 |_=>false end.
Definition c_word(word:bits):Prop:=exists row,List.In row c_rows /\
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row(low 32(low 16 word))=true /\
 legal row(low 32(low 16 word))=true.
Definition imc_word(word:bits):Prop:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word \/c_word word.
Definition domain choices initial whole:Prop:=forall id store,
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store ->FrontendIMInstructionDomain.FrontendIMInstructionDomain.frontend_enabled store ->
 imc_word(Store.acc 47213%num store).
Lemma c_word_low16 word:c_word(low 16 word)<->c_word word.
Proof. unfold c_word. rewrite(low_low _ (leqnn 16)). reflexivity. Qed.
Lemma c_word_low32 word:c_word(low 32 word)<->c_word word.
Proof. unfold c_word. rewrite(low_low _ (Logic.eq_refl true:16<=32)). reflexivity. Qed.
Lemma imc_word_low32 word:imc_word(low 32 word)<->imc_word word.
Proof. unfold imc_word. rewrite FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_low32 c_word_low32. reflexivity. Qed.
Lemma imc_word_fit64 word:
 imc_word(LoCircuit.LoCircuit.fit(Fuint 64)word)<->imc_word word.
Proof.
 unfold imc_word. rewrite FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64.
 unfold c_word. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (low_low _ (Logic.eq_refl true:16<=64)). reflexivity.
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
Lemma rows_bound:List.Forall(fun row=>row<33)c_rows.
Proof. vm_compute;repeat constructor. Qed.
Lemma masks_16:all(fun row=>
 (RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)==zext 32(low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))) &&
 (low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))==zext 16(low 16(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))))c_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma class_guard_low16 row word:List.In row c_rows ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row(low 32 word)=
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row(low 32(low 16 word)).
Proof.
 move=>Member.
 have/andP[/eqP Mask /eqP Mask32]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ masks_16 Member.
 have Pattern:forall w,RVCInstructionPatterns.RVCInstructionPatterns.matches row(low 32 w)=
 (RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)==
 zext 32(zext 16(andB(low 16 w)(low 16(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))))).
 { move=>w. unfold RVCInstructionPatterns.RVCInstructionPatterns.matches.
   rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   have Width:size(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))=64.
   { rewrite Mask size_zext size_low. reflexivity. }
   rewrite -{2}Width low_size. rewrite {1}Mask.
   rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ (size_low _ _))(low_low _ (leqnn 32)).
   rewrite {1}Mask32. rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 16 16 _ _ (size_low _ _)). reflexivity. }
 unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard. rewrite !Pattern(low_low _ (leqnn 16)).
 have Bound:row<33.
 { exact(proj1(List.Forall_forall _ _)rows_bound row Member). }
 destruct row as[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|row]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];try discriminate Bound;
 unfold RVCInstructionPatterns.RVCInstructionPatterns.exclusion;
 rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 16 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 16 _ Logic.eq_refl);reflexivity.
Qed.
Lemma normal_rows_included:all(fun row=>row \in c_rows)FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem normal_c_word_included word:FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_word word ->c_word word.
Proof.
 move=>[row[Member[Guard Legal]]].
 have NewMember:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ normal_rows_included Member).
 exists row. split;first exact NewMember. split;first by rewrite -class_guard_low16.
 have Bound:row<33.
 { exact(proj1(List.Forall_forall _ _)rows_bound row NewMember). }
 destruct row as[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|row]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];try discriminate Bound;
 unfold legal,rd_nonzero,nzimm;
 cbn[FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.legal FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.rd_nonzero FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.nzimm]in Legal;
 unfold FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.rd_nonzero,FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.nzimm in Legal;
 rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 16 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 16 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 16 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 16 _ Logic.eq_refl);
 rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ Logic.eq_refl)in Legal;
 try reflexivity;try exact Legal;move/andP:Legal=>[_ Legal];exact Legal.
Qed.
Theorem normal_imc_word_included word:FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.imc_word word ->imc_word word.
Proof. move=>[IM|C];[left;exact IM|right;exact(normal_c_word_included word C)]. Qed.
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
 have Low:=DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low 2 64 (low 32(low 16 word)) _ _ (Logic.eq_refl true) Mask (esym Match).
 rewrite(low_low _ (Logic.eq_refl true:2<=32))(low_low _ (Logic.eq_refl true:2<=16)) in Low.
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
End FrontendIMCLegalInstructionDomain.
