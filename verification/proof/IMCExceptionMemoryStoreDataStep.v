From NutProof Require IMCExceptionMemoryOwner IMCExceptionCompressedStoreDataStep IMCExceptionStoreDataIndexedStep IMCExceptionFinalOldHead.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryActualSelection IMCStorePayloadBoundaryFacts IMCMemoryConcreteEventSupport RFPhaseIndexedReadBridge RFOperandIndexedReadBridge CompressedMemoryStoreOperandFromPacket CompressedMemoryDataPointFormatStore CompressedMemoryRequestPayload RFOperandIndexedSelectedRead RFOperandIndexedReadBridge FrontendIMCLegalInstructionDomain.
From NutProof Require MemoryZeroStoreInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointFormatStore MemoryStoreNarrowFormat MemoryStoreDataAssertionBridge ReferenceMemoryNarrowZeroWrite MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
Module IMCExceptionMemoryStoreDataStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma indexed_from_bank state index:RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation state ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation index state.
Proof.
 move=>Bank Positive Bound. have[PM RM]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.pair_members index Positive Bound.
 have Member:List.In index(iota 1 31).
 { apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
   rewrite mem_iota. apply/andP;split;[exact Positive|exact Bound]. }
 have[Physical[Reference Register]]:=proj1(List.Forall_forall _ _)RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.paired_fields index Member.
 exact(Bank(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.dut_lane index)(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane index)PM RM(Logic.eq_trans Physical(Logic.eq_sym Reference))).
Qed.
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
Theorem actual_data inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_payload_event(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9124%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Init Along Domain Execution Evaluate Enabled Boundary IH.
 have Width:=MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_enable_width_enable view Enabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Width.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 before_tokens before_stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 destruct Boundary as[Ordinary|[op[StoreKind[Pattern Payload]]]].
 - have Event:=IMCStorePayloadBoundaryFacts.IMCStorePayloadBoundaryFacts.compatible_ordinary choices k states tokens stores previous edge_inputs view Origin Ordinary.
   apply(IMCExceptionStoreDataIndexedStep.IMCExceptionStoreDataIndexedStep.compatible_store_data before after before_tokens before_stores events inputs initial entry labels cache query output Ledger Init Along Domain Execution Evaluate Enabled Event).
   move=>Clear. exact(indexed_from_bank _ _ (IH Clear)).
 - have Selected:=IMCMemoryActualSelection.IMCMemoryActualSelection.compressed_selected view op ltac:(rewrite StoreKind;exact Valid)Pattern.
   exact(IMCExceptionCompressedStoreDataStep.IMCExceptionCompressedStoreDataStep.actual_data before after before_tokens before_stores events op inputs initial entry labels cache query output Ledger Init Along Domain Execution Evaluate Enabled StoreKind Selected Payload IH).
Qed.
End Actual.
End IMCExceptionMemoryStoreDataStep.
