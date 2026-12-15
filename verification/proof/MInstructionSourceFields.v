From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require MInstructionFamilyDecode MInstructionCaptureNormal CSRRegisterSourceKindWord DecoderMaskProjection DUTDecodedInstructionSources.
Module MInstructionSourceFields.



Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pattern_fit op word:NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(LoCircuit.LoCircuit.fit(Fuint 64)word)<->NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op word.
Proof.
 unfold NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 rewrite(low_low _ (leqnn 64)). reflexivity.
Qed.
Lemma pattern_low2 op word:NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op word ->low 2 word=[::true;true].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))
 (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.mask Logic.eq_refl)in Low.
 have Literal:low 2(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.literal op)=[::true;true]by destruct op;vm_compute;reflexivity.
 rewrite Literal in Low. exact(Logic.eq_sym Low).
Qed.
Lemma noncompressed op second store:NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second)store) ->NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false.
Proof.
 move=>Pattern. rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(pattern_low2 op _ Pattern). reflexivity.
Qed.
Theorem actual_source_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction false)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 2 ->
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 19 15(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 24 20(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Pattern FU.
 have[Clear _]:=MInstructionCaptureNormal.MInstructionCaptureNormal.from_actual_fu2 view op Pattern FU.
 have Class:=NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.actual_class view op false Pattern Clear.
 have Plain:=noncompressed op false _ Pattern.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1,NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2. rewrite PC Imm Plain. split;reflexivity.
Qed.
Print Assumptions actual_source_fields.
End MInstructionSourceFields.
