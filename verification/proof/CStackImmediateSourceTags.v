From Coq Require Import List ZArith btauto.Btauto.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CStackImmediateCaptureDecode DUTRVCBitwiseReadIndices DUTDecodedInstructionSources RVCInstructionPatterns DecoderMaskExtract CBasicImmediateSelection DUTBitwiseFunctionSelection DUTClassInputConditions CSRRegisterSourceKindDecode DUTMemoryFunctionSelection DUTFunctionPriorityLane0 DUTFUPriorityLane0 DUTBitwiseDestinationControl DUTInstructionClassPriority DecoderMaskProjection ReferenceRFStandardSourceLeaves.
Module CStackImmediateSourceTags.
Definition row op:=match op with CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN=>0|CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP=>9 end.
Definition rmask op:=RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)).
Definition rliteral op:=RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)).
Lemma bool_identity b:(if b then true else false)=b.
Proof. by case:b. Qed.
Lemma bool_constant (b c:bool):(if b then c else c)=c.
Proof. by case:b. Qed.
Lemma mask_projection op word:
 low 64(andB(low 64(andB word(CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.mask op)))(rmask op))=low 64(andB word(rmask op)).
Proof.
 rewrite !DecoderMaskProjection.DecoderMaskProjection.low_andB !(low_low _ (leqnn 64)).
 move:(size_low 64 word). generalize(low 64 word)=>w Width.
 destruct op.
 all:do 64 (destruct w as[|? w];first discriminate Width).
 all:destruct w;[|discriminate Width].
 all:vm_compute;rewrite ?bool_identity ?bool_constant;reflexivity.
Qed.
Lemma literal_projection op:
 low 64(andB(CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.literal op)(rmask op))=rliteral op.
Proof. destruct op;reflexivity. Qed.
Lemma class_pattern op word:CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern op word ->RVCInstructionPatterns.RVCInstructionPatterns.class_guard(row op)word.
Proof.
 move=>/andP[/eqP Match _]. apply/andP;split;last by destruct op.
 apply/eqP. change(rliteral op=low 64(andB word(rmask op))).
 rewrite -(mask_projection op word) -Match literal_projection. reflexivity.
Qed.
Theorem actual_tags{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(ActualRegisterLane.ActualRegisterLane.lane_store view)=9 /\
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(ActualRegisterLane.ActualRegisterLane.lane_store view)=0.
Proof.
 move=>Pattern. have Guard:=class_pattern op _ Pattern.
 have Bound:row op<33 by destruct op.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false Bound Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true Bound Guard).
 destruct op;split;reflexivity.
Qed.
Lemma decoded_left word:DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded 9 word=from_nat 5 2.
Proof. reflexivity. Qed.
End CStackImmediateSourceTags.
