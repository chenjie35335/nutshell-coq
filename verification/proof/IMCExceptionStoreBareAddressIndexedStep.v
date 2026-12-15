From NutProof Require IMCExceptionMemoryOwner IMCExceptionReferenceMemoryVMOff IMCExceptionStoreVirtualAddressIndexedStep.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedReadBridge FrontendIMCLegalInstructionDomain.
From NutProof Require MemoryStoreAddressFourEventSupport MemoryCanonicalAddress39 ReferenceMemoryStoresAddress ReferenceRFIndexedRead RFSelectedRegisterReadAgreement DUTMemoryStoreRecordedFields ReferenceMemoryStoreLeftIndex MemoryAddressPointSource MemoryStoreAddressPointOldHead MemoryStoreAddressEnableWidthGate DUTMemoryReportAddressRoute DUTMemoryRequestAddress MemoryZeroStoreInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointDoubleStore MemoryStoreDataAssertionBridge ReferenceMemoryStoreDoubleActiveData MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
Module IMCExceptionStoreBareAddressIndexedStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Section Actual.
Context {choices cycle older i0 s0 i1 s1}
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)
 (before_tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(before_stores:nat->option Store.t)(events:seq ledger_event).
Let k:=cycle.+1.
Let view:=after.
Let states:=s1.
Let previous:=s0.
Let edge_inputs:=i1.
Let tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)before_tokens.
Let stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)before_stores.
Theorem supported_store_address inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 (exists store_size,store_size<4 /\MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern store_size(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9128%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9127%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled Event IH.
 destruct Event as[store_size[Bound[Pattern Canonical]]].
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))by exists store_size;exact(conj Bound Pattern).
 have Actual:=IMCExceptionStoreVirtualAddressIndexedStep.IMCExceptionStoreVirtualAddressIndexedStep.supported_store_virtual_address before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Ordinary IH.
 have WidthEnabled:=MemoryStoreAddressEnableWidthGate.MemoryStoreAddressEnableWidthGate.address_enable_width_enable view Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view WidthEnabled.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have VMoff:=IMCExceptionReferenceMemoryVMOff.IMCExceptionReferenceMemoryVMOff.reached_store_vm_off choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)store_size Initialize (proj1 Scope) Reached Bound.
 have Ref:=ReferenceMemoryStoresAddress.ReferenceMemoryStoresAddress.actual_store_virtual_address view store_size Bound Pattern Valid VMoff.
 have RefRead:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port view RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_member.
 cbn zeta in RefRead. rewrite RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_root in RefRead.
 have FitBase:LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite RefRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have ImmWidth:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))= 64.
 { rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50209 _). }
 rewrite FitBase(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ImmWidth)in Ref.
 rewrite Actual Ref.
 exact(MemoryCanonicalAddress39.MemoryCanonicalAddress39.format_roundtrip _ Canonical).
Qed.
End Actual.
End IMCExceptionStoreBareAddressIndexedStep.
