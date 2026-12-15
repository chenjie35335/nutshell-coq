From NutProof Require IMCExceptionMemoryOwner IMCExceptionReferenceMemoryVMOff IMCExceptionLoadVirtualAddressIndexedStep IMCExceptionLoadBareAddressIndexedStep IMCExceptionCompressedLoadAddressStep.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedReadBridge FrontendIMCLegalInstructionDomain.
From NutProof Require ReferenceMemoryOrdinaryLoadsAddress MemoryOrdinaryLoadAddressEventSupport MemoryCanonicalAddress39 ReferenceMemoryLD ReferenceRFIndexedRead RFSelectedRegisterReadAgreement DUTMemoryLoadRecordedFields ReferenceMemoryLoadLeftIndex MemoryAddressPointSource MemoryLoadAddressPointOldHead MemoryLoadAddressEnableWidthGate DUTMemoryReportAddressRoute DUTMemoryRequestAddress MemoryOrdinaryLoadInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointDoubleStore MemoryStoreDataAssertionBridge ReferenceMemoryStoreDoubleActiveData MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
From NutProof Require IMCMemoryConcreteEventSupport MemoryAddressRFIndexed.
Module IMCExceptionLoadAddressEventStep.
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
Theorem actual_address inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 82)lo_module_0_ports lo_module_0_stmts lo_assert_82_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.load_address_event(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9140%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9139%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled Event IH.
 destruct Event as[Ordinary|[op[StoreKind[Pattern Canonical]]]].
 - apply(IMCExceptionLoadBareAddressIndexedStep.IMCExceptionLoadBareAddressIndexedStep.supported_ordinary_address before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Ordinary).
   move=>Reset. apply MemoryAddressRFIndexed.MemoryAddressRFIndexed.from_full. exact(IH Reset).
 - exact(IMCExceptionCompressedLoadAddressStep.IMCExceptionCompressedLoadAddressStep.actual_address before after before_tokens before_stores events op inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled StoreKind Pattern Canonical IH).
Qed.
End Actual.
End IMCExceptionLoadAddressEventStep.
