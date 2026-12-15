From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedReadBridge IMNoExceptionExecutionDomain EXMemoryNoExceptionFinalOldHead IMNoExceptionStoreByteDataIndexedStep IMNoExceptionStoreHalfDataIndexedStep IMNoExceptionStoreWordDataIndexedStep IMNoExceptionStoreDoubleDataIndexedStep.
From NutProof Require MemoryZeroStoreInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointFormatStore MemoryStoreNarrowFormat MemoryStoreDataAssertionBridge ReferenceMemoryNarrowZeroWrite MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
Module IMNoExceptionStoreDataIndexedStep.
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
Theorem compatible_store_data inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 (exists n,n<4 /\MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern n(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 match n with
 |0=>extract 7 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 8
 |1=>extract 15 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 16
 |2=>extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 32
 |_=>True end) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9124%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled [n[Bound[Pattern Payload]]] IH.
 destruct n as[|[|[|[|n]]]];try discriminate Bound.
 - exact(IMNoExceptionStoreByteDataIndexedStep.IMNoExceptionStoreByteDataIndexedStep.supported_byte_low_zero_data before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Pattern Payload IH).
 - exact(IMNoExceptionStoreHalfDataIndexedStep.IMNoExceptionStoreHalfDataIndexedStep.supported_half_low_zero_data before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Pattern Payload IH).
 - exact(IMNoExceptionStoreWordDataIndexedStep.IMNoExceptionStoreWordDataIndexedStep.supported_word_low_zero_data before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Pattern Payload IH).
 - exact(IMNoExceptionStoreDoubleDataIndexedStep.IMNoExceptionStoreDoubleDataIndexedStep.supported_double_data before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Pattern IH).
Qed.
Theorem compatible_generated_assert79 inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 (exists n,n<4 /\MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern n(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 match n with
 |0=>extract 7 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 8
 |1=>extract 15 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 16
 |2=>extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 32
 |_=>True end) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(LoFormalExpr.LoFormalExpr.Cycle k)states.
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Event IH.
 apply(MemoryStoreDataAssertionBridge.MemoryStoreDataAssertionBridge.write_from_data_equality view).
 move=>Enabled.
 exact(compatible_store_data inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Event IH).
Qed.
End Actual.
End IMNoExceptionStoreDataIndexedStep.
Print Assumptions IMNoExceptionStoreDataIndexedStep.compatible_store_data.
Print Assumptions IMNoExceptionStoreDataIndexedStep.compatible_generated_assert79.
