From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CRegisterAddReferencePattern CRegisterAddRawSourceFields CRegisterAddCaptureDestination CheckerBitwiseCompletePacket.
Module CRegisterAddPacketPattern.







Lemma checker_low32 word:low 32(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=low 32 word.
Proof.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite(low_low _ (leqnn 32))(low_low _ (Logic.eq_refl true:32<=64)).
Qed.
Lemma checker_rs word:extract 6 2(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=extract 6 2 word.
Proof.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 64 _ Logic.eq_refl). reflexivity.
Qed.
Theorem capture_pattern choices phase previous inputs states p0 old i0 s0
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(capture:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 old i0 s0)op:
 is_zero(Store.acc(CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture) ->
 CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
Proof.
 move=>Active Instruction.
 have[Compare _]:=CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.selected_factors reference op Active. rewrite -(CRegisterAddReferencePattern.CRegisterAddReferencePattern.compare_identity op)in Compare.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)reference(CRegisterAddReferencePattern.CRegisterAddReferencePattern.row_member op)Compare.
 have NZ:=CRegisterAddReferencePattern.CRegisterAddReferencePattern.selected_rs_nonzero reference op Active. have[_ Decode]:=CRegisterAddReferencePattern.CRegisterAddReferencePattern.active_instruction reference op Active.
 rewrite Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction checker_low32 in Match.
 rewrite Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction checker_rs in NZ.
 exact(CRegisterAddReferencePattern.CRegisterAddReferencePattern.from_low_match op _ Match NZ).
Qed.
End CRegisterAddPacketPattern.
