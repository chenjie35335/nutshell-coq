From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemorySameLedgerAddress ReferenceCompressedMemoryVirtualAddress CompressedMemoryDecodeSelection EXMemoryReportJointWitness EXMemoryReportJointHistory DUTMemoryReportAddressOwnerStep DUTMemoryReportWidthOwnerExecution EXFunctionHistory EXWBCheckerTokenStep ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module CompressedMemoryRequestVirtualAddress.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* A genuine retained request supplies FU1 via the ordinary LD address
   witness. The only value relation used is the preceding RF induction
   hypothesis of this same ledger. No operand or final-address premise. *)
Theorem actual_request_virtual_address choices inputs initial k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner captured op:
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured) ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 exists issue,stores owner=Some issue /\
 DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured=
 LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token.
 have[issue[Recorded[Left[Right Address]]]]:=CompressedMemorySameLedgerAddress.CompressedMemorySameLedgerAddress.actual_captured_address choices inputs initial k older i0 s0 i1 s1 tokens stores events before after owner captured op Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token.
 exists issue. split;first exact Recorded.
 exact(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.captured_to_virtual after op _ Address).
Qed.
Print Assumptions actual_request_virtual_address.
End CompressedMemoryRequestVirtualAddress.
