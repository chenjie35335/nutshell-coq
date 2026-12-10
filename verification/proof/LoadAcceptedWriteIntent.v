From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadAcceptedPageFaultClear EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable EXWriteEnableHistory EXDestinationHistory LSURawWriteIntent PipelineIncompleteNoFlush WBUControlFields WBUValidCycle WBUControlContract MemoryQueueResetReference.
Module LoadAcceptedWriteIntent.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.

Theorem accepted_ex_controls choices inputs initial k older i0 previous i1 states
 (before:V.edge_view choices(F.Cycle k)older i0 previous)
 (response:V.edge_view choices(F.Cycle k.+1)previous i1 states)
 tokens stores entry labels cache query output captured owner issue:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EF.execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k.+1 previous i1 states response tokens stores entry labels cache query output ->
 is_zero(Store.acc 9358%num(A.lane_store response))=false ->
 entry=Some captured ->J.capture_token captured=Some owner ->T.ex_token tokens=Some owner ->
 stores owner=Some issue ->Store.acc 8333%num issue=[::true] ->
 is_zero(Store.acc 8256%num(A.lane_store before))=true ->
 Store.acc 7967%num(A.lane_store response)=from_nat 3 1 /\
 Store.acc 41698%num(A.lane_store response)=[::true] /\
 Store.acc 7962%num(A.lane_store response)=C.fit(Fuint 5)(Store.acc 8332%num issue) /\
 Store.acc 8320%num(A.lane_store response)=[::false].
Proof.
 move=>Initialize Along Execution Accepted Entry Token Slot Recorded RecordedWEN Incomplete.
 have History:=EF.projects_trace Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k.+1 previous i1 states response tokens stores entry labels cache query output Execution.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History captured Entry.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History captured Entry.
 have[Flush[EXFlush WBFlush]]:=PipelineIncompleteNoFlush.PipelineIncompleteNoFlush.incomplete_next_no_flush
  choices(F.Cycle k)(F.Cycle k.+1)older i0 previous i1 states before response Incomplete.
 have[FU[Input[LoadMis[StoreMis Rest]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment
  Q.LoadQueue choices inputs initial k.+1 states tokens stores entry labels cache query output(F.Cycle k.+1)previous i1 response
  captured owner Initialize Along History Witness Reached Token Slot Flush.
 have[PF ClearPF]:=LoadAcceptedPageFaultClear.LoadAcceptedPageFaultClear.accepted_page_fault_clear
  choices inputs initial k older i0 previous i1 states before response tokens stores entry labels cache query output Initialize Along Execution Accepted.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have RawWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices k.+1 states tokens stores
  Origin(V.view_state response)(V.view_root response)owner Slot.
 have Destination:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices k.+1 states tokens stores
  Origin(V.view_state response)(V.view_root response)owner Slot.
 rewrite Recorded in RawWEN,Destination. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in RawWEN,Destination.
 rewrite RecordedWEN in RawWEN.
 have Enabled:=LSURawWriteIntent.LSURawWriteIntent.lsu_raw_write_clear response FU RawWEN StoreMis LoadMis ClearPF.
 exact(conj FU(conj Enabled(conj Destination WBFlush))).
Qed.

Theorem accepted_wb_controls choices inputs initial k older i0 previous i1 states i2 next_states
 (before:V.edge_view choices(F.Cycle k)older i0 previous)
 (response:V.edge_view choices(F.Cycle k.+1)previous i1 states)
 (writeback:V.edge_view choices(F.Cycle k.+2)states i2 next_states)
 tokens stores entry labels cache query output captured owner issue:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EF.execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  k.+1 previous i1 states response tokens stores entry labels cache query output ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of Q.LoadQueue(V.view_state response))=true ->
 is_zero(Store.acc 9358%num(A.lane_store response))=false ->
 entry=Some captured ->J.capture_token captured=Some owner ->T.ex_token tokens=Some owner ->
 stores owner=Some issue ->Store.acc 8333%num issue=[::true] ->
 is_zero(Store.acc 8256%num(A.lane_store before))=true ->Store.acc 8256%num(A.lane_store response)=[::true] ->
 Store.acc 8029%num(A.lane_store writeback)=[::true] /\
 Store.acc 8027%num(A.lane_store writeback)=C.fit(Fuint 5)(Store.acc 8332%num issue).
Proof.
 move=>Initialize Along Execution Normal Accepted Entry Token Slot Recorded RecordedWEN Incomplete Consume.
 have[FU[Enabled[Destination Flush]]]:=accepted_ex_controls choices inputs initial k older i0 previous i1 states
  before response tokens stores entry labels cache query output captured owner issue Initialize Along Execution Accepted Entry Token Slot Recorded RecordedWEN Incomplete.
 have Active:is_zero(Store.acc 8256%num(A.lane_store response))=false by rewrite Consume.
 have Reset:is_zero(Store.acc 1297%num(A.lane_store response))=true.
 { rewrite -(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset response Q.LoadQueue). exact Normal. }
 have NoFlush:is_zero(Store.acc 8320%num(A.lane_store response))=true by rewrite Flush.
 have[_[Target Payload]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(F.Cycle k.+1)(F.Cycle k.+2)
  previous i1 states i2 next_states response writeback Active.
 have Live:=WBUValidCycle.WBUValidCycle.valid_two_views choices(F.Cycle k.+1)(F.Cycle k.+2)previous i1 states i2 next_states response writeback Active Reset NoFlush.
 have WBPayload:Store.acc 7875%num(A.lane_store writeback)=[::true]by rewrite Payload Enabled.
 split.
 - exact(WBUControlContract.WBUControlContract.rfwen_from_payload_and_valid writeback WBPayload Live).
 - by rewrite Target Destination P.fit_idempotent.
Qed.
Print Assumptions accepted_wb_controls.
End LoadAcceptedWriteIntent.
