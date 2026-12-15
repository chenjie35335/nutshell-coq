From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CControlCaptureDecode DUTRVCBitwiseReadIndices RVCInstructionPatterns DUTDecodedInstructionSources ReferenceRFStandardSourceLeaves.
Module CControlSourceTags.
Definition row:=CControlCaptureDecode.CControlCaptureDecode.O.row.
Definition left_tag op:=match op with CControlCaptureDecode.CControlCaptureDecode.O.CJ=>0|CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ|CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ=>6|_=>4 end.
Definition right_tag(op:CControlCaptureDecode.CControlCaptureDecode.O.operation):=0.
Definition pattern:=CControlCaptureDecode.CControlCaptureDecode.O.pattern.
Lemma bound op:row op<33.
Proof. exact(CControlCaptureDecode.CControlCaptureDecode.O.row_bound op). Qed.
Theorem actual_tags {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(ActualRegisterLane.ActualRegisterLane.lane_store view)=left_tag op /\DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(ActualRegisterLane.ActualRegisterLane.lane_store view)=right_tag op.
Proof.
 move=>Family. have Guard:=RVCFamilyGuards.RVCFamilyGuards.guard_implies_class _ _ Family. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false(bound op)Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true(bound op)Guard).
 destruct op;split;reflexivity.
Qed.
Lemma register_decoded op word:
 (op=CControlCaptureDecode.CControlCaptureDecode.O.CJR \/ op=CControlCaptureDecode.CControlCaptureDecode.O.CJALR) ->
 DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(left_tag op)word=extract 11 7 word.
Proof.
 move=>Cases. destruct Cases as[Case|Case];subst op;
 change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word);
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 word)).
Qed.
End CControlSourceTags.
