From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRVCBitwiseReadIndices RVCInstructionPatterns DUTDecodedInstructionSources ReferenceRFStandardSourceLeaves.
Module CRegisterAddSourceTags.



Inductive operation:=CMV|CADD.
Definition row op:=match op with CMV=>27|CADD=>30 end.
Definition left_tag op:=match op with CMV=>5|CADD=>2 end.
Definition right_tag op:=match op with CMV=>0|CADD=>5 end.
Definition pattern op word:=RVCInstructionPatterns.RVCInstructionPatterns.class_guard(row op)word.
Lemma bound op:row op<33.
Proof. destruct op;reflexivity. Qed.
Theorem actual_tags {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=left_tag op /\NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=right_tag op.
Proof.
 move=>Guard. unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false(bound op)Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true(bound op)Guard).
 destruct op;split;reflexivity.
Qed.
(* Actual C.MV uses rs2 on the left and x0 on the right; the reference uses
   zero+rs2, so the arithmetic bridge uses addition commutativity. C.ADD
   uses all five rd and rs2 bits; no prime-register shortcut. *)
Lemma decoded_left op word:
 DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(left_tag op)word=
 match op with CMV=>extract 6 2 word|CADD=>extract 11 7 word end.
Proof.
 destruct op.
 - change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 6 2 word)=extract 6 2 word).
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 6 2 word)).
 - change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word).
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 word)).
Qed.
Lemma decoded_right op word:
 DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(right_tag op)word=match op with CMV=>zeros 5|CADD=>extract 6 2 word end.
Proof.
 destruct op;first reflexivity.
 change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 6 2 word)=extract 6 2 word).
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 6 2 word)).
Qed.
End CRegisterAddSourceTags.
