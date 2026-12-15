From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require MULHighArithmetic DUTMULHighResultFacts ReferenceRFStandardSourceLeaves.
Module MULHighModeArithmetic.


Definition left op word:=match op with NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned=>zext 1 word|_=>sext 1 word end.
Definition right op word:=match op with NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned=>sext 1 word|_=>zext 1 word end.
Definition calculate op l r:=match op with
 |NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedSigned=>NutProof.MULHighArithmetic.MULHighArithmetic.signed64 l r
 |NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.SignedUnsigned=>extract 127 64(LoFirrtl.Sfull_mul(low 64 l)(zext 1(low 64 r)))
 |NutProof.DUTMULHighResultFacts.DUTMULHighResultFacts.UnsignedUnsigned=>extract 127 64(full_mul(low 64 l)(low 64 r)) end.
Lemma encoded_high op l r:
 size l=64 ->size r=64 ->
 extract 127 64(LoFirrtl.Sfull_mul(left op l)(right op r))=calculate op l r.
Proof.
 move=>LS RS.
 have LL:low 64 l=l by rewrite -{1}LS;exact(low_size _).
 have RR:low 64 r=r by rewrite -{1}RS;exact(low_size _).
 destruct op;rewrite /left /right /calculate /NutProof.MULHighArithmetic.MULHighArithmetic.signed64 LL RR.
 - have Eq:=f_equal(extract 127 64)(NutProof.MULHighArithmetic.MULHighArithmetic.sign_extended_product l r LS RS).
   rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 128 _ Logic.eq_refl)in Eq. exact Eq.
 - have Eq:=f_equal(extract 127 64)(NutProof.MULHighArithmetic.MULHighArithmetic.mixed_extended_product l r LS RS).
   rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 128 _ Logic.eq_refl)in Eq. exact Eq.
 - have Eq:=f_equal(extract 127 64)(NutProof.MULHighArithmetic.MULHighArithmetic.unsigned_extended_product l r LS RS).
   rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 127 64 128 _ Logic.eq_refl)in Eq. exact Eq.
Qed.
Print Assumptions encoded_high.
End MULHighModeArithmetic.
