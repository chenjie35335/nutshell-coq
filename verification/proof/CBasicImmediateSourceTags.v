From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CBasicImmediateSelection DUTRVCBitwiseReadIndices RVCInstructionPatterns DUTDecodedInstructionSources ReferenceRFStandardSourceLeaves.
Module CBasicImmediateSourceTags.




Definition left_tag op:=match op with NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CADDI=>2|_=>0 end.
Definition right_tag(op:NutProof.CBasicImmediateSelection.CBasicImmediateSelection.operation):=0.
Theorem actual_tags {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=left_tag op /\NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=right_tag op.
Proof.
 move=>Guard. unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false(NutProof.CBasicImmediateSelection.CBasicImmediateSelection.row_bound op)Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true(NutProof.CBasicImmediateSelection.CBasicImmediateSelection.row_bound op)Guard).
 destruct op;split;reflexivity.
Qed.
Lemma decoded_left op word:
 DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(left_tag op)word=
 match op with NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CADDI=>extract 11 7 word|_=>zeros 5 end.
Proof.
 destruct op;try reflexivity.
 change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word).
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 word)).
Qed.
Lemma decoded_right op word:
 DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(right_tag op)word=zeros 5.
Proof. reflexivity. Qed.
End CBasicImmediateSourceTags.
