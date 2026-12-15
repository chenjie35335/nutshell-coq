From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require ReferenceRFStandardSourceLeaves DUTBitwiseImmediateI JALRInstructionClassDecode ADDFunctionFaultClear CSRRegisterSourceKindWord DecoderMaskProjection DUTDecodedInstructionSources.
Module JALRPatternBits.



Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pattern_fit word:NutProof.JALRInstructionClassDecode.JALRInstructionClassDecode.pattern(LoCircuit.LoCircuit.fit(Fuint 64)word)<->NutProof.JALRInstructionClassDecode.JALRInstructionClassDecode.pattern word.
Proof.
 unfold NutProof.JALRInstructionClassDecode.JALRInstructionClassDecode.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 rewrite(low_low _ (leqnn 64)). reflexivity.
Qed.
Lemma pattern_low2 word:NutProof.JALRInstructionClassDecode.JALRInstructionClassDecode.pattern word ->low 2 word=[::true;true].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<= 64))
 (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word NutProof.JALRInstructionClassDecode.JALRInstructionClassDecode.mask Logic.eq_refl) in Low.
 change([::true;true]=low 2 word)in Low. exact(Logic.eq_sym Low).
Qed.
Lemma noncompressed second store:NutProof.JALRInstructionClassDecode.JALRInstructionClassDecode.pattern(Store.acc(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second)store) ->NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false.
Proof.
 move=>Pattern. rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(pattern_low2 _ Pattern). reflexivity.
Qed.
End JALRPatternBits.
