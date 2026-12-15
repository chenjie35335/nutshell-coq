From NutProof Require IMCExceptionMemoryOwner IMCExceptionReferenceMemoryVMOff IMCExceptionLoadVirtualAddressIndexedStep.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedReadBridge FrontendIMCLegalInstructionDomain.
From NutProof Require ReferenceMemoryOrdinaryLoadsAddress MemoryOrdinaryLoadAddressEventSupport MemoryCanonicalAddress39 ReferenceMemoryLD ReferenceRFIndexedRead RFSelectedRegisterReadAgreement DUTMemoryLoadRecordedFields ReferenceMemoryLoadLeftIndex MemoryAddressPointSource MemoryLoadAddressPointOldHead MemoryLoadAddressEnableWidthGate DUTMemoryReportAddressRoute DUTMemoryRequestAddress MemoryOrdinaryLoadInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointDoubleStore MemoryStoreDataAssertionBridge ReferenceMemoryStoreDoubleActiveData MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
Module IMCExceptionLoadBareAddressIndexedStep.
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
Theorem supported_ordinary_address inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 82)lo_module_0_ports lo_module_0_stmts lo_assert_82_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 (exists fun3,fun3<7 /\MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern fun3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.virtual_address(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9140%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9139%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled Event IH.
 destruct Event as[fun3[Bound[Pattern Canonical]]].
 have Ordinary:MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.ordinary(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))by exists fun3;exact(conj Bound Pattern).
 have Actual:=IMCExceptionLoadVirtualAddressIndexedStep.IMCExceptionLoadVirtualAddressIndexedStep.supported_load_virtual_address before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Ordinary IH.
 have WidthEnabled:=MemoryLoadAddressEnableWidthGate.MemoryLoadAddressEnableWidthGate.address_enable_width_enable view Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view WidthEnabled.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have VMoff:=IMCExceptionReferenceMemoryVMOff.IMCExceptionReferenceMemoryVMOff.reached_load_vm_off choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)fun3 Initialize (proj1 Scope) Reached Bound.
 have Ref:=ReferenceMemoryOrdinaryLoadsAddress.ReferenceMemoryOrdinaryLoadsAddress.actual_ordinary_virtual_address view fun3 Bound Pattern Valid VMoff.
 have RefRead:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port view RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_member.
 cbn zeta in RefRead. rewrite RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.first_port_root in RefRead.
 have FitBase:LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite RefRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have ImmWidth:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))= 64.
 { rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _). }
 rewrite FitBase(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ImmWidth)in Ref.
 rewrite Actual Ref.
 exact(MemoryCanonicalAddress39.MemoryCanonicalAddress39.format_roundtrip _ Canonical).
Qed.
End Actual.
End IMCExceptionLoadBareAddressIndexedStep.
