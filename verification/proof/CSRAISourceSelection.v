From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTCAndiImmediate CSRAIInstructionClassDecode RVCInstructionPatterns DUTRVCImmediateInterpretation CBasicImmediateLookup DUTRawDecodedImmediate DUTDecodedInstructionSources CSRRegisterSourceKindWord DecoderMaskProjection DUTRVCDecodedRegisters.
Module CSRAISourceSelection.







Lemma class_guard word:CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern word ->RVCInstructionPatterns.RVCInstructionPatterns.class_guard 12 word.
Proof. move=>Match. change(CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern word&&true). by rewrite Match. Qed.
Lemma low_two word:CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern word ->low 2 word=[::true;false].
Proof.
 move=>Match. have Low:=f_equal(low 2)(elimT eqP Match).
 have Mask:low 2 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.mask=ones 2 by reflexivity.
 have Literal:low 2 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.literal=[::true;false]by reflexivity.
 rewrite(low_low _(Logic.eq_refl true:2<= 64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. exact(Logic.eq_sym Low).
Qed.
Theorem compressed {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof. move=>Pattern. by rewrite /DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two _ Pattern). Qed.
Theorem actual_tags {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(ActualRegisterLane.ActualRegisterLane.lane_store view)= 6 /\DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(ActualRegisterLane.ActualRegisterLane.lane_store view)= 0.
Proof.
 move=>Pattern. have Guard:=class_guard _ Pattern.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag 12 _ false Logic.eq_refl Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag 12 _ true Logic.eq_refl Guard).
 split;reflexivity.
Qed.
Theorem immediate_tag word:CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern word ->DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false word= 10.
Proof. move=>Pattern. rewrite DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation(DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate 12 _ Logic.eq_refl(class_guard _ Pattern)). reflexivity. Qed.
Theorem actual_immediate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern. rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 exact(DUTCAndiImmediate.DUTCAndiImmediate.selected_lookup _(immediate_tag _ Pattern)(compressed view Pattern)).
Qed.
Print Assumptions actual_immediate.
End CSRAISourceSelection.
