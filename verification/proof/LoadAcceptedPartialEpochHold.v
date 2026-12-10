From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedEpochContext EXMemoryPendingOwnerEpochTrap EXMemoryAcceptedCausalContext EXMemoryCacheOwnerCompletion PipelineResetCoherence EXMemoryAcceptedOwnerTiming EXMemorySuccessfulReportResetOrigin EXMemoryPendingPartialControlStep EXMemoryRetainedPartialFlag EXMemoryReportCheckerTiming.
Module LoadAcceptedPartialEpochHold.
Module CC:=EXMemoryAcceptedEpochContext.EXMemoryAcceptedEpochContext.
Module Backend:=EXMemoryAcceptedCausalContext.EXMemoryAcceptedCausalContext.
Module CH:=EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Lemma execution_prefix q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole states.
Proof. move=> E. destruct E;assumption. Qed.
Theorem accepted_partial_epoch_hold q choices inputs initial k states tokens stores entry labels cache query output older edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 next_inputs next_states
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states next_inputs next_states)
 (nt:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (ns:=EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store view)stores)
 (ne:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (nl:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state next))ne labels)
 (nc:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)
 (nq:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)
 (no:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k.+1 states next_inputs next_states next nt ns ne nl nc nq no ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 exists e id issue,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\
 ((EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None /\
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token nt=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token nt=None /\ne=Some e /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store next)=from_nat 2 3 /\
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store next)=[::true]) \/
 CH.current_epoch_trap q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.point_of view tokens stores entry labels cache query output)).
Proof.
 move=>Initialize Along E NextE Accepted Normal Partial.
 have[credit[e[id[issue[Cache[Entry[Token[Recorded[Origin Context]]]]]]]]]:=
 CC.accepted_receipt_owned_context_or_epoch_trap q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along E Accepted Normal.
 exists e,id,issue. split;first exact Entry. split;first exact Token. split;first exact Recorded.
 destruct Context as[Owned|Trap];last by right.
 left. destruct Owned as[Slot[WB[State[TrapOff[CurrentReset CurrentRawReset]]]]].
 have Response:=Backend.execution_enqueue_is_backend q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output E Accepted.
 have Reset:=CurrentReset.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have NextHistory:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NextE.
 have Prefix:=execution_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have NextPrefix:=execution_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NextE.
 destruct NextPrefix as[nextsample[nextsamples[nextfuture[NextWhole NextRun]]]].
 have RawReset:is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite -(EXMemorySuccessfulReportResetOrigin.EXMemorySuccessfulReportResetOrigin.same_execution_reset_alias _ _ _ _ _ _ _ _ view _ _ _ _ _ _ _ E). exact Reset. }
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite State. reflexivity. }
 have Window:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { right. exact Busy. }
 have NoTrap:is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite TrapOff.
 have[Flush[PF Rest]]:=EXMemoryNormalPendingOwnerMinimalWait.EXMemoryNormalPendingOwnerMinimalWait.owner_context q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id Initialize Along History NoTrap Entry Token Slot WB.
 have[Consume[Outer[NextEX[NextWB NextState]]]]:=EXMemoryPendingPartialControlStep.EXMemoryPendingPartialControlStep.owned_partial_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id Whole Initialize Along Run History Entry Token Slot WB State Partial PF Response.
 rewrite Reset in NextEX,NextState.
 have Metadata:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_capture_hold view k tokens entry Busy.
 rewrite RawReset Entry in Metadata.
 have NextEntry:ne=Some e. { unfold ne. rewrite Entry. exact Metadata. }
 have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older edge_inputs states next_inputs next_states view next DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store next)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in Carry.
 have NextMode:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store next)=from_nat 2 3.
 { rewrite Carry. exact NextState. }
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k.+1 next_states nt ns ne nl nc nq no(LoFormalExpr.LoFormalExpr.Cycle k.+1)states next_inputs next NextHistory.
 have[NextFlush OtherFlush]:=PipelineEmptyWBTokenNoFlush.PipelineEmptyWBTokenNoFlush.no_wb_token_no_flush next nt Valid NextWB.
 have W0:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have R0:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Equal0:=EXMemoryRetainedPartialFlag.EXMemoryRetainedPartialFlag.owner_preserves_partial q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view e id Initialize Along History W0 R0 Token Slot Flush.
 have W1:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ NextHistory e NextEntry.
 have R1:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ NextHistory e NextEntry.
 have Equal1:=EXMemoryRetainedPartialFlag.EXMemoryRetainedPartialFlag.owner_preserves_partial q choices inputs initial k.+1 next_states nt ns ne nl nc nq no(LoFormalExpr.LoFormalExpr.Cycle k.+1)states next_inputs next e id Initialize Along NextHistory W1 R1 Token NextEX NextFlush.
 have NextPartial:Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store next)=[::true].
 { rewrite -Equal1 Equal0. exact Partial. }
 exact(conj Slot(conj WB(conj Consume(conj NextEX(conj NextWB(conj NextEntry(conj NextMode NextPartial))))))).
Qed.
Print Assumptions accepted_partial_epoch_hold.
End LoadAcceptedPartialEpochHold.
