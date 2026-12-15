From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CNOPInstructionClassDecode CSRRegisterSourceKindWord SUBFunctionFaultClear DUTRVCBitwiseReadIndices DUTRVCPatternInterpretation DUTRawSourceKinds DUTRawRegisterSource DUTDecodedInstructionSources DUTDestinationControlBindings DUTBitwiseDestinationPorts.
Module CNOPRawSourceFields.
Lemma pattern_fit word:CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern(LoCircuit.LoCircuit.fit(Fuint 64)word)<->CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern word.
Proof. unfold CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (leqnn 64)). reflexivity. Qed.
Lemma low_two word:CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern word ->low 2 word=[::true;false].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word CNOPInstructionClassDecode.CNOPInstructionClassDecode.mask Logic.eq_refl)in Low.
 change([::true;false]=low 2 word)in Low. exact(Logic.eq_sym Low).
Qed.
Lemma compressed {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 move=>Pattern. rewrite /DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two _ Pattern). reflexivity.
Qed.
Lemma rvc_guard word:CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern word ->RVCInstructionPatterns.RVCInstructionPatterns.class_guard 5 word.
Proof.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 5)=CNOPInstructionClassDecode.CNOPInstructionClassDecode.mask by vm_compute.
 have Literal:RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 5)=CNOPInstructionClassDecode.CNOPInstructionClassDecode.literal by vm_compute.
 have Exclusion:forall w,RVCInstructionPatterns.RVCInstructionPatterns.exclusion 5 w=true by move=>w;reflexivity.
 move=>Pattern. unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 by rewrite Exclusion andbT Mask Literal.
Qed.
End CNOPRawSourceFields.
