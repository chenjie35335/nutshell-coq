From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require FrontendIMInstructionDomain ReferenceMemoryWidthFromMask DecoderMaskDisjoint.
Module IMMemoryReferencePartner.
Lemma incompatible_partners:
 all(fun selected=>all(fun r=>match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r with None=>true|Some _=>
 andB(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 selected)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)!=andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 selected)
 end)ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors)ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem im_matched_partner_none word r:
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r=None.
Proof.
 move=>[selected[Member Match]]Row Pattern.
 have SelectedMember:=proj1(List.Forall_forall _ _)ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members selected Member.
 have[Width _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded selected SelectedMember.
 have Facts:=proj1(List.Forall_forall _ _)ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts r Row.
 have RefWidth:size(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)= 32:=@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_padded_size r Facts.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ incompatible_partners Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Row.
 destruct(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r)as[partner|]eqn:Partner;last reflexivity.
 cbn in Different.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 selected)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)(size_low _ _)Width RefWidth.
 rewrite Match Pattern in Cross.
 move/negP:Different=>Different. exfalso. apply Different. apply/eqP. exact Cross.
Qed.
Theorem im_matched_partner_legal word r:
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 match ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r with None=>True|Some _=>extract 11 7(low 32 word)<>zeros 5 end.
Proof. move=>IM Row Match. rewrite(im_matched_partner_none word r IM Row Match). exact I. Qed.
End IMMemoryReferencePartner.
Print Assumptions IMMemoryReferencePartner.im_matched_partner_legal.
