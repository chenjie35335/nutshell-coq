From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CBasicImmediateSelection DUTRVCBitwiseReadIndices RVCInstructionPatterns DUTDecodedInstructionSources ReferenceRFStandardSourceLeaves.
Module CBasicImmediateSourceTags.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Module O:=CBasicImmediateSelection.CBasicImmediateSelection.
Definition left_tag op:=match op with O.CADDI=>2|_=>0 end.
Definition right_tag(op:O.operation):=0.
Theorem actual_tags {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 O.pattern op(Store.acc 3388%num(L.lane_store view)) ->
 S.rvc_tag false false(L.lane_store view)=left_tag op /\S.rvc_tag false true(L.lane_store view)=right_tag op.
Proof.
 move=>Guard. unfold S.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false(O.row_bound op)Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true(O.row_bound op)Guard).
 destruct op;split;reflexivity.
Qed.
Lemma decoded_left op word:
 DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(left_tag op)word=
 match op with O.CADDI=>extract 11 7 word|_=>zeros 5 end.
Proof.
 destruct op;try reflexivity.
 change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word).
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 word)).
Qed.
Lemma decoded_right op word:
 DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(right_tag op)word=zeros 5.
Proof. reflexivity. Qed.
End CBasicImmediateSourceTags.
