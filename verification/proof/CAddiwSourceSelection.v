From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CAddiwInstructionClassDecode RVCInstructionPatterns DUTRVCImmediateInterpretation CBasicImmediateLookup DUTRawDecodedImmediate DUTDecodedInstructionSources CSRRegisterSourceKindWord DecoderMaskProjection DUTRVCDecodedRegisters.
Module CAddiwSourceSelection.
Module D:=CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.
Module R:=RVCInstructionPatterns.RVCInstructionPatterns.
Module I:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Module W:=DUTRawRegisterSource.DUTRawRegisterSource.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Lemma class_guard word:D.pattern word ->R.class_guard 7 word.
Proof. move=>Match. change(D.pattern word&&true). by rewrite Match. Qed.
Lemma low_two word:D.pattern word ->low 2 word=[::true;false].
Proof.
 move=>Match. have Low:=f_equal(low 2)(elimT eqP Match).
 have Mask:low 2 D.mask=ones 2 by reflexivity.
 have Literal:low 2 D.literal=[::true;false]by reflexivity.
 rewrite(low_low _(Logic.eq_refl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. exact(Logic.eq_sym Low).
Qed.
Theorem compressed {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->W.is_compressed false(L.lane_store view)=true.
Proof. move=>Pattern. by rewrite /W.is_compressed /W.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /W.instruction(low_two _ Pattern). Qed.
Theorem actual_tags {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->S.rvc_tag false false(L.lane_store view)= 2 /\S.rvc_tag false true(L.lane_store view)= 0.
Proof.
 move=>Pattern. have Guard:=class_guard _ Pattern.
 unfold S.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,W.instruction.
 rewrite(R.class_selects_tag 7 _ false Logic.eq_refl Guard)(R.class_selects_tag 7 _ true Logic.eq_refl Guard).
 split;reflexivity.
Qed.
Theorem immediate_tag word:D.pattern word ->DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false word= 12.
Proof. move=>Pattern. rewrite I.decode_interpretation(I.class_selects_immediate 7 _ Logic.eq_refl(class_guard _ Pattern)). reflexivity. Qed.
Theorem actual_immediate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->
 Store.acc 3333%num(L.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi(W.instruction_word false(L.lane_store view)).
Proof.
 move=>Pattern. rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 exact(CBasicImmediateLookup.CBasicImmediateLookup.caddi_lookup _(immediate_tag _ Pattern)(compressed view Pattern)).
Qed.
Print Assumptions actual_tags.
Print Assumptions actual_immediate.
End CAddiwSourceSelection.
