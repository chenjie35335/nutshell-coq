From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require CSRRegisterSourceKindDecode DecoderMaskProjection MstatusBitProjection MscratchInstructionFields DUTRawRegisterSource DUTRawSourceKinds DUTDecodedInstructionSources.
Module CSRRegisterSourceKindWord.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Lemma literal_low2 op : List.In op D.operations -> low 2 (D.literal op)=[::true;true].
Proof.
 unfold D.operations. intros [Same|[Same|[Same|[Same|[Same|[Same|False]]]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Lemma pattern_low2 op word : List.In op D.operations -> D.pattern op word -> low 2 word=[::true;true].
Proof.
 move=> Class /eqP Pattern. have Low:=f_equal (low 2) Pattern.
 rewrite (low_low _ (Logic.eq_refl true : 2<=64))
   (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word D.mask Logic.eq_refl)
   (literal_low2 op Class) in Low.
 exact (Logic.eq_sym Low).
Qed.
Lemma extract_zero hi word : extract hi 0 word=low (hi+1) word.
Proof. by rewrite /extract /high size_low subn0 !subnn zeros0 drop0 cat0s. Qed.
Lemma checker_low2 word : extract 1 0 (MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=low 2 word.
Proof.
 rewrite extract_zero MscratchInstructionFields.MscratchInstructionFields.checker_expression_low
   MstatusBitProjection.MstatusBitProjection.fit_uint_low.
 rewrite (low_low _ (Logic.eq_refl true : 2<=32)) (low_low _ (Logic.eq_refl true : 2<=64)).
 reflexivity.
Qed.
Theorem noncompressed op second store :
 List.In op D.operations -> D.pattern op (Store.acc (R.instruction second) store) ->
 R.is_compressed second store=false.
Proof.
 move=> Class Pattern. rewrite /R.is_compressed /R.instruction_word checker_low2 (pattern_low2 op _ Class Pattern).
 reflexivity.
Qed.
Theorem source_fields op second store :
 List.In op D.operations -> D.pattern op (Store.acc (R.instruction second) store) ->
 S.class_tag second store=4 ->
 DUTRawSourceKinds.DUTRawSourceKinds.kind1 second store=false /\
 S.selected1 second store=LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (R.instruction_word second store)).
Proof.
 move=> Class Pattern Tag.
 have Clear:=noncompressed op second store Class Pattern.
 split.
 - rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind1 Tag /SourceKindTableSemantics.SourceKindTableSemantics.pc_source.
   by rewrite andbF.
 - rewrite /S.selected1 Tag /SourceKindTableSemantics.SourceKindTableSemantics.pc_source Clear.
   reflexivity.
Qed.
Corollary zero_index op second store :
 List.In op D.operations -> D.pattern op (Store.acc (R.instruction second) store) ->
 S.class_tag second store=4 -> extract 19 15 (R.instruction_word second store)=zeros 5 ->
 DUTRawSourceKinds.DUTRawSourceKinds.kind1 second store=false /\ S.selected1 second store=zeros 5.
Proof.
 move=> Class Pattern Tag Zero. have [Kind Index]:=source_fields op second store Class Pattern Tag.
 split; first exact Kind. rewrite Index Zero. reflexivity.
Qed.
Print Assumptions source_fields.
Print Assumptions zero_index.
End CSRRegisterSourceKindWord.
