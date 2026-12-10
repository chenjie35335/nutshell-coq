From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require MInstructionFamilyDecode MInstructionCaptureNormal CSRRegisterSourceKindWord DecoderMaskProjection DUTDecodedInstructionSources.
Module MInstructionSourceFields.
Module D:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pattern_fit op word:D.pattern op(LoCircuit.LoCircuit.fit(Fuint 64)word)<->D.pattern op word.
Proof.
 unfold D.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 rewrite(low_low _ (leqnn 64)). reflexivity.
Qed.
Lemma pattern_low2 op word:D.pattern op word ->low 2 word=[::true;true].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))
 (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word D.mask Logic.eq_refl)in Low.
 have Literal:low 2(D.literal op)=[::true;true]by destruct op;vm_compute;reflexivity.
 rewrite Literal in Low. exact(Logic.eq_sym Low).
Qed.
Lemma noncompressed op second store:D.pattern op(Store.acc(R.instruction second)store) ->R.is_compressed second store=false.
Proof.
 move=>Pattern. rewrite /R.is_compressed /R.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(pattern_low2 op _ Pattern). reflexivity.
Qed.
Theorem actual_source_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 D.pattern op(Store.acc(R.instruction false)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 2 ->
 S.selected1 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 19 15(R.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 S.selected2 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(extract 24 20(R.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Pattern FU.
 have[Clear _]:=MInstructionCaptureNormal.MInstructionCaptureNormal.from_actual_fu2 view op Pattern FU.
 have Class:=D.actual_class view op false Pattern Clear.
 have Plain:=noncompressed op false _ Pattern.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(S.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(S.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 unfold S.selected1,S.selected2. rewrite PC Imm Plain. split;reflexivity.
Qed.
Print Assumptions actual_source_fields.
End MInstructionSourceFields.
