From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CBasicImmediateReferenceSelection CBasicImmediateRawSourceFields CBasicImmediateCaptureDestination CheckerBitwiseCompletePacket.
Module CBasicImmediatePacketPattern.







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
 is_zero(Store.acc(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture) ->
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
Proof.
 move=>Active Instruction.
 have Compare:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.selected_compare reference op Active.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row op)reference(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row_member op)Compare.
 have[_ Decode]:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.active_instruction reference op Active.
 rewrite Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction checker_low32 in Match.
 have Pure:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.from_low_match op _ Match.
 unfold CBasicImmediateSelection.CBasicImmediateSelection.pattern,RVCInstructionPatterns.RVCInstructionPatterns.class_guard. rewrite Pure.
 destruct op.
 - have RD:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.caddi_rd_nonzero reference Active.
   by rewrite Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction checker_rd in RD.
 - reflexivity.
 - have RD:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.clui_rd_not_two reference Active.
   by rewrite Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction checker_rd in RD.
Qed.
End CBasicImmediatePacketPattern.
