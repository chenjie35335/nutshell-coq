From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require ReferenceRFStandardSourceLeaves DUTBitwiseImmediateI JALRInstructionClassDecode ADDFunctionFaultClear CSRRegisterSourceKindWord DecoderMaskProjection DUTDecodedInstructionSources.
Module JALRPatternBits.
Module D:=JALRInstructionClassDecode.JALRInstructionClassDecode.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pattern_fit word:D.pattern(LoCircuit.LoCircuit.fit(Fuint 64)word)<->D.pattern word.
Proof.
 unfold D.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 rewrite(low_low _ (leqnn 64)). reflexivity.
Qed.
Lemma pattern_low2 word:D.pattern word ->low 2 word=[::true;true].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<= 64))
 (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word D.mask Logic.eq_refl) in Low.
 change([::true;true]=low 2 word)in Low. exact(Logic.eq_sym Low).
Qed.
Lemma noncompressed second store:D.pattern(Store.acc(R.instruction second)store) ->R.is_compressed second store=false.
Proof.
 move=>Pattern. rewrite /R.is_compressed /R.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(pattern_low2 _ Pattern). reflexivity.
Qed.
End JALRPatternBits.
