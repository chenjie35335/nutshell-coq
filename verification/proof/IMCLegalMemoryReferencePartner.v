From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require FrontendIMCLegalInstructionDomain RVCInstructionPatterns ReferenceMemoryWidthFromMask DecoderMaskDisjoint DecoderMaskProjection IMMemoryReferencePartner.
Module IMCLegalMemoryReferencePartner.
Definition cmask row:=low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)).
Definition cliteral row:=low 32(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)).
Lemma incompatible_partners:
 all(fun selected=>all(fun r=>match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r with None=>true|Some _=>
 ((selected==24)||(selected==25)) ||
 (andB(cliteral selected)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)!=andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r)(cmask selected))
 end)ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors)FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem imc_matched_partner_legal word r:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word word ->List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r with None=>True|Some _=>extract 11 7(low 32 word)<>zeros 5 end.
Proof.
 move=>[IM|[selected[Member[Guard Legal]]]] Row Pattern.
 - exact(IMMemoryReferencePartner.IMMemoryReferencePartner.im_matched_partner_legal word r IM Row Pattern).
 - rewrite -(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.class_guard_low16 selected word Member)in Guard.
   have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ incompatible_partners Member.
   have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Row.
   destruct(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r)as[partner|]eqn:Partner;last exact I.
   cbn in Different.
   move/orP:Different=>[Special|Different].
   + move/orP:Special=>[/eqP Same|/eqP Same];subst selected;
     change((extract 11 7(low 32(low 16 word))!=zeros 5)=true)in Legal;
     rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 (low 16 word)Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 16 word Logic.eq_refl)in Legal;
     rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 word Logic.eq_refl);
     move/eqP:Legal;exact(fun X=>X).
   + move/andP:Guard=>[/eqP Match _].
     have Low:=f_equal(low 32)Match.
     rewrite(low_low _ (Logic.eq_refl true:32<=64)) DecoderMaskProjection.DecoderMaskProjection.low_andB in Low.
     change(cliteral selected=andB(low 32(low 32 word))(cmask selected))in Low.
     rewrite(low_low _ (leqnn 32))in Low.
     have Facts:=proj1(List.Forall_forall _ _)ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts r Row.
     have RefWidth:size(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=32:=@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_padded_size r Facts.
     have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(cmask selected)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)(size_low _ _)(size_low _ _)RefWidth.
     rewrite -Low Pattern in Cross.
     move/negP:Different=>Different. exfalso. apply Different. apply/eqP. exact Cross.
Qed.
End IMCLegalMemoryReferencePartner.
