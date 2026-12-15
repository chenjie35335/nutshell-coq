From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCLegalityNodes CStackImmediateReferenceSelection CStackImmediateRawSourceFields CStackImmediateCaptureDestination CheckerBitwiseCompletePacket.
Module CStackImmediatePacketPattern.








Lemma checker_low32 word:low 32(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=low 32 word.
Proof.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=64)).
Qed.
Lemma checker_rd word:extract 11 7(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=extract 11 7 word.
Proof.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 64 _ Logic.eq_refl). reflexivity.
Qed.
Theorem capture_pattern choices phase previous inputs states p0 old i0 s0
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(capture:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 old i0 s0)op:
 is_zero(Store.acc(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture) ->
 CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
Proof.
 move=>Active Instruction.
 have Compare:=CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active reference(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.row op)(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.row_member op)Active.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.row op)reference(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.row_member op)Compare.
 have[_ Decode]:=CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.active_instruction reference op Active.
 rewrite Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction checker_low32 in Match.
 have Pure:=CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.from_low_match op _ Match.
 unfold CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern. rewrite Pure.
 destruct op;last reflexivity.
 have Partner:=CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.selected_partner reference CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN Active.
 rewrite(ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_36063 reference)Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction in Partner.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 64 _ Logic.eq_refl)in Partner.
 case NZ:(extract 12 5(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))!=zeros 8);first reflexivity.
 rewrite NZ in Partner. discriminate Partner.
Qed.
End CStackImmediatePacketPattern.
