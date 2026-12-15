From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryRequestVirtualAddress ReferenceCompressedMemoryReportAddress ReferenceCompressedMemoryReadFields MemoryCanonicalAddress39 DUTMemoryReportAddressRoute CompressedMemorySameLedgerAddress ReferenceCompressedMemoryVirtualAddress CompressedMemoryDecodeSelection EXMemoryReportJointWitness EXMemoryReportJointHistory DUTMemoryReportAddressOwnerStep DUTMemoryReportWidthOwnerExecution EXFunctionHistory EXWBCheckerTokenStep ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module CompressedMemoryRequestReportAddress.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition virtual_address op store:=LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryReadFields.ReferenceCompressedMemoryReadFields.base_read op)store))
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num store))).
(* The final event has the same address-representation and VM-off scope as
   the ordinary IM endpoint. Neither predicate is an output equality. *)
Theorem actual_request_report_address choices inputs initial k older i0 s0 i1 s1 tokens stores events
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
 is_zero(Store.acc(ReferenceCompressedMemoryReportAddress.ReferenceCompressedMemoryReportAddress.vm_gate op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(virtual_address op(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=
 Store.acc(ReferenceCompressedMemoryReportAddress.ReferenceCompressedMemoryReportAddress.report_port op)(ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=>Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token VMoff Canonical.
 have[issue[Recorded Address]]:=CompressedMemoryRequestVirtualAddress.CompressedMemoryRequestVirtualAddress.actual_request_virtual_address choices inputs initial k older i0 s0 i1 s1 tokens stores events before after owner captured op Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token.
 have Report:=ReferenceCompressedMemoryReportAddress.ReferenceCompressedMemoryReportAddress.actual_report_address after op Selected VMoff.
 have Sum:=ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.actual_virtual_sum after op.
 change(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after)=virtual_address op(ActualRegisterLane.ActualRegisterLane.lane_store after))in Sum.
 have LeafCanonical:MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after))by rewrite Sum.
 have[Width _]:=LeafCanonical.
 rewrite Address(MemoryCanonicalAddress39.MemoryCanonicalAddress39.format_roundtrip _ LeafCanonical)Report(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width). reflexivity.
Qed.
Print Assumptions actual_request_report_address.
End CompressedMemoryRequestReportAddress.
