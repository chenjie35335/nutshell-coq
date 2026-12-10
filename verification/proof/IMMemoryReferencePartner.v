From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require FrontendIMInstructionDomain ReferenceMemoryWidthFromMask DecoderMaskDisjoint.
Module IMMemoryReferencePartner.
Module I:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module B:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module W:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Lemma incompatible_partners:
 all(fun selected=>all(fun r=>match B.partner r with None=>true|Some _=>
 andB(M.literal32 selected)(W.ref_mask r)!=andB(W.ref_literal r)(M.mask32 selected)
 end)B.selectors)G.im_rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem im_matched_partner_none word r:
 I.im_word word ->List.In r B.selectors ->
 andB(low 32 word)(W.ref_mask r)=W.ref_literal r ->B.partner r=None.
Proof.
 move=>[selected[Member Match]]Row Pattern.
 have SelectedMember:=proj1(List.Forall_forall _ _)G.members selected Member.
 have[Width _]:=proj1(List.Forall_forall _ _)M.padded selected SelectedMember.
 have Facts:=proj1(List.Forall_forall _ _)B.selectors_facts r Row.
 have RefWidth:size(W.ref_mask r)= 32:=@B.mask_padded_size r Facts.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ incompatible_partners Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Row.
 destruct(B.partner r)as[partner|]eqn:Partner;last reflexivity.
 cbn in Different.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(M.mask32 selected)(W.ref_mask r)(size_low _ _)Width RefWidth.
 rewrite Match Pattern in Cross.
 move/negP:Different=>Different. exfalso. apply Different. apply/eqP. exact Cross.
Qed.
Theorem im_matched_partner_legal word r:
 I.im_word word ->List.In r B.selectors ->
 andB(low 32 word)(W.ref_mask r)=W.ref_literal r ->
 match B.partner r with None=>True|Some _=>extract 11 7(low 32 word)<>zeros 5 end.
Proof. move=>IM Row Match. rewrite(im_matched_partner_none word r IM Row Match). exact I. Qed.
End IMMemoryReferencePartner.
Print Assumptions IMMemoryReferencePartner.im_matched_partner_legal.
