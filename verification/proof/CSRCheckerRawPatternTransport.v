From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSRReferenceDestination CSRResetBubbles WBUInstructionContract GeneralCommitObservation CSRInstructionMaskTransport MscratchInstructionFields ParameterizedRFTransitionCone.
Module CSRCheckerRawPatternTransport.
Theorem actual_ex_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)).
Proof.
 move=> Class Pattern.
 have[Valid[_ Decode]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction reference op Class Pattern.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb reference.
 have Consume:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=false.
 { case Gate:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)));last reflexivity.
   rewrite Gate /= ?andbF in Formula. rewrite Formula in Valid. discriminate Valid. }
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices p0 p1 older i0 s0 i1 s1 ex wb Consume.
 have Raw:=GeneralCommitObservation.reference_instruction_two_views_general choices p1 p2 s0 i1 s1 i2 s2 wb reference.
 rewrite WB in Raw.
 have Transport:Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)).
 { unfold MscratchInstructionFields.MscratchInstructionFields.checker_expression. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Raw|-*. exact Raw. }
 rewrite Decode Transport in Pattern.
 exact(proj1(CSRInstructionMaskTransport.CSRInstructionMaskTransport.checker_pattern op _)Pattern).
Qed.
Print Assumptions actual_ex_pattern.
End CSRCheckerRawPatternTransport.
