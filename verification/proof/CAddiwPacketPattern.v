From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCAddiwSelection CAddiwInstructionClassDecode ReferenceSLLWGuardExclusion MscratchInstructionFields ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone DUTRawRegisterSource.
Module CAddiwPacketPattern.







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
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(capture:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 old i0 s0):
 is_zero(Store.acc 23817%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture) ->
 CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
Proof.
 move=>Active Instruction.
 have Compare:=ReferenceCAddiwSelection.ReferenceCAddiwSelection.selected_compare reference Active.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern ReferenceCAddiwSelection.ReferenceCAddiwSelection.row reference ReferenceCAddiwSelection.ReferenceCAddiwSelection.row_member Compare.
 have[_ Decode]:=ReferenceCAddiwSelection.ReferenceCAddiwSelection.active_instruction reference Active.
 rewrite Decode Instruction /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction checker_low32 in Match.
 exact(ReferenceCAddiwSelection.ReferenceCAddiwSelection.from_low_match _ Match).
Qed.
End CAddiwPacketPattern.
