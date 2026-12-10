From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSRReadOperandAddressHistory CSRCheckerRawPatternTransport.
Module CSRReadCheckerAddressTransport.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Theorem actual_reference_csr_field choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (ex:V.edge_view choices p0 older i0 s0)
 (wb:V.edge_view choices p1 s0 i1 s1)
 (reference:V.edge_view choices p2 s1 i2 s2)op:
 List.In op D.operations ->D.pattern op(Store.acc 14936%num(A.lane_store reference)) ->
 extract 31 20(Store.acc 14936%num(A.lane_store reference))=
 extract 31 20(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7678%num(A.lane_store ex))).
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
 rewrite Decode Transport.
 exact(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 31 20(erefl true:31<32)).
Qed.
Theorem same_owner_reference_address choices k older i0 s0 i1 s1 i2 s2 tokens stores
 (ex:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (wb:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op D.operations ->D.pattern op(Store.acc 14936%num(A.lane_store reference)) ->
 Store.acc 41539%num(A.lane_store ex)=from_nat 7 op ->
 Store.acc 43683%num(A.lane_store ex)=extract 31 20(Store.acc 14936%num(A.lane_store reference)).
Proof.
 move=>History Slot Class Pattern Normal.
 have Raw:=CSRCheckerRawPatternTransport.CSRCheckerRawPatternTransport.actual_ex_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference op Class Pattern.
 rewrite(CSRReadOperandAddressHistory.CSRReadOperandAddressHistory.same_owner_address choices k s0 tokens stores older i0 ex owner op History Slot Class Raw Normal).
 rewrite(actual_reference_csr_field choices _ _ _ _ _ _ _ _ _ _ ex wb reference op Class Pattern)
 (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 31 20(erefl true:31<64)). reflexivity.
Qed.
Print Assumptions actual_reference_csr_field.
Print Assumptions same_owner_reference_address.
End CSRReadCheckerAddressTransport.
