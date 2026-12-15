From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DecoderMaskProjection.
Module FrontendIMNonAtomicOpcode.



Lemma rows_low7:all(fun row=>(low 7(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 row)==ones 7)&&(low 7(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 row)!=from_nat 7 47))NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem im_non_atomic word:NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->low 7 word<>from_nat 7 47.
Proof.
 move=>[row[Member Match]].
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ rows_low7 Member.
 move/andP:Check=>[/eqP Mask Different].
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 7(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 row)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 row)Mask Match.
 rewrite(low_low _ (erefl true:7<=32))in Low.
 move=>Same. rewrite -Low Same eqxx in Different. discriminate Different.
Qed.
End FrontendIMNonAtomicOpcode.
Print Assumptions FrontendIMNonAtomicOpcode.im_non_atomic.
