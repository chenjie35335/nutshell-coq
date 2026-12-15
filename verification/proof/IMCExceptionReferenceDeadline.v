From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionQueueTiming IMCExceptionReferenceSafe IMCExceptionEpochAlignment
 IMCExceptionQueueDeadline IMCExceptionEventHistory.
From NutProof Require FrontendIMCLegalInstructionDomain EXMemoryAcceptedReferenceDeadline MemorySuccessfulReferenceSafetyV2 EXIssueHistoryPrefix MemoryQueueExecutionDeadline MemorySuccessfulReferenceSafety EXMemoryAcceptedReferenceRow EXMemoryAcceptedOwnerTimingFull EXMemoryAcceptedOwnerTimingPartial MemoryQueueResetReference DUTLSUPartialFlagBinary.
Module IMCExceptionReferenceDeadline.
(* The induction hypothesis ends at limit. Read the actual checker
   flag only under a witnessed non-trapping report, with its exact delay. *)
Theorem successful_reference_local_deadline q choices inputs initial limit:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) limit ->
 IMCExceptionQueueDeadline.IMCExceptionQueueDeadline.bounded limit q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Proof.
 move=> Initialize Along Domain Prior.
 have Support:=IMCExceptionEpochAlignment.IMCExceptionEpochAlignment.memory_windows choices inputs initial Initialize Along Domain.
 unfold IMCExceptionQueueDeadline.IMCExceptionQueueDeadline.bounded.
 intros n older i0 s0 i1 s1 i2 s2 i3 s3 v0 v1 v2 v3 tokens stores entry labels cache query output
 Within E0 E1 E2 E3 Accepted Normal.
 pose (t1:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens n(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens).
 pose (m1:=EXFunctionHistory.EXFunctionHistory.record_issue n(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores).
 pose (e1:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry).
 pose (l1:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))e1 labels).
 pose (c1:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance n(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache).
 pose (q1:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query n(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query).
 pose (o1:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output).
 pose (t2:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens n.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)t1).
 pose (m2:=EXFunctionHistory.EXFunctionHistory.record_issue n.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)m1).
 pose (e2:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)t1 e1).
 pose (l2:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2))e2 l1).
 pose (c2:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance n.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)t1 c1).
 pose (q2:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query n.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)t1 q1).
 pose (o2:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)q1 o1).
 pose (t3:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens n.+1.+1(ActualRegisterLane.ActualRegisterLane.lane_store v2)t2).
 pose (m3:=EXFunctionHistory.EXFunctionHistory.record_issue n.+1.+1(ActualRegisterLane.ActualRegisterLane.lane_store v2)m2).
 pose (e3:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n.+1.+1(ActualRegisterLane.ActualRegisterLane.lane_store v2)t2 e2).
 pose (l3:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v3))e3 l2).
 pose (c3:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance n.+1.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)t2 c2).
 pose (q3:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query n.+1.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)t2 q2).
 pose (o3:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)q2 o2).
 have QueueNormal:=Normal.
 rewrite(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset v0 q)in Normal.
 unfold MemoryQueueExecutionDeadline.MemoryQueueExecutionDeadline.physical_drain.
 rewrite(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset v1 q)
 (MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset v2 q)
 (MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset v3 q).
 case Reset1:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)));last reflexivity.
 case Reset2:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)));last by rewrite orbT.
 case Reset3:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v3)));last by rewrite orbT.
 cbn [negb orb].
 have[e[owner[issue[r[Entry[Token[At[Member[Kind Pattern]]]]]]]]]:=EXMemoryAcceptedReferenceRow.EXMemoryAcceptedReferenceRow.accepted_reference_row q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Support E0 Accepted.
 change(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_write r=EXMemoryRecordedReferenceReady.EXMemoryRecordedReferenceReady.queue_write q)in Kind.
 have History0:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0.
 have Pipeline0:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n s0 tokens stores entry labels cache query output History0.
 have Origin0:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin q choices n s0 tokens stores entry labels cache query output Pipeline0.
 have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices n s0 tokens stores Origin0 owner issue At.
 have Bound1:Nat.lt owner n.+1 by lia.
 have Bound2:Nat.lt owner n.+2 by lia.
 have[partial PartialWord]:=DUTLSUPartialFlagBinary.DUTLSUPartialFlagBinary.partial_bit v0.
 destruct partial.
 - have[other[otherowner[otherissue[Entry'[Token'[At' Timing]]]]]]:=IMCExceptionQueueTiming.IMCExceptionQueueTiming.accepted_partial_checker_timing q choices inputs initial n s0 tokens stores entry labels cache query output older i0 v0 i1 s1 v1 i2 s2 v2 Initialize Along Support E0 E1 Accepted PartialWord.
   rewrite Entry in Entry'. inversion Entry';subst other.
   rewrite Token in Token'. inversion Token';subst otherowner.
   rewrite At in At'. inversion At';subst otherissue.
   destruct Timing as[Cancelled|[Checker BusyMode]].
   + rewrite Normal Reset1 Reset2 in Cancelled. discriminate Cancelled.
   + change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t3=Some owner)in Checker.
     have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3.
     have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n.+3 s3 t3 m3 e3 l3 c3 q3 o3 History.
     have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin q choices n.+3 s3 t3 m3 e3 l3 c3 q3 o3 Pipeline.
     have FutureAt:m3 owner=Some issue.
     { unfold m3,m2,m1.
       rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old _ _ _ _ Bound2).
       rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old _ _ _ _ Bound1)(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old _ _ _ _ Bound). exact At. }
     have AtChecker:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _
      History (ActualFlatEdgeView.ActualFlatEdgeView.view_state v3) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v3).
     have Paired:=Prior n.+3 (ActualRegisterLane.ActualRegisterLane.lane_store v3) ltac:(lia) AtChecker.
     have History1:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1.
     have AtEX:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _
      History1 (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
     have Window:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window (ActualRegisterLane.ActualRegisterLane.lane_store v1)
      by right; rewrite BusyMode.
     have NoTrap:=IMCExceptionEpochAlignment.IMCExceptionEpochAlignment.reached_window choices inputs initial
      Initialize Along Domain _ _ AtEX Window.
     have Clear:=IMCExceptionEventHistory.IMCExceptionEventHistory.quiet v1 v2 v3 Paired NoTrap.
     have Safe:=IMCExceptionReferenceSafe.IMCExceptionReferenceSafe.observed_owner_safe q choices inputs initial n.+3 s2 i3 s3 v3 t3 m3 e3 l3 c3 q3 o3 owner issue r Initialize Domain History Checker FutureAt ltac:(rewrite(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset v3 q);exact Reset3)Member Pattern Clear.
     have Ready:=MemorySuccessfulReferenceSafety.MemorySuccessfulReferenceSafety.safe_same_owner_ready v3 n.+3 t3 m3 owner issue r q Origin Checker FutureAt Member Kind Pattern Safe.
     by rewrite Ready ?orbT.
 - have Prefix:=EXMemoryAcceptedOwnerTimingPartial.EXMemoryAcceptedOwnerTimingPartial.execution_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0.
   destruct Prefix as[sample[samples[future[Whole Run]]]].
   have[other[otherowner[otherissue[Entry'[Token'[At'[Consume[WB Checker]]]]]]]]:=EXMemoryAcceptedOwnerTimingFull.EXMemoryAcceptedOwnerTimingFull.accepted_full_checker_timing q choices inputs initial sample samples future n s0 tokens stores entry labels cache query output older i0 v0(LoFormalExpr.LoFormalExpr.Cycle n.+1)i1 s1 v1 Whole Initialize Along Support Run E0 Accepted PartialWord.
   rewrite Entry in Entry'. inversion Entry';subst other.
   rewrite Token in Token'. inversion Token';subst otherowner.
   rewrite At in At'. inversion At';subst otherissue.
   change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t2=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)) && is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))then Some owner else None))in Checker.
   rewrite Normal Reset1 in Checker.
   have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E2.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n.+2 s2 t2 m2 e2 l2 c2 q2 o2 History.
   have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin q choices n.+2 s2 t2 m2 e2 l2 c2 q2 o2 Pipeline.
   have FutureAt:m2 owner=Some issue.
   { unfold m2,m1.
     rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old _ _ _ _ Bound1)(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old _ _ _ _ Bound). exact At. }
   have AtChecker:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _
    History (ActualFlatEdgeView.ActualFlatEdgeView.view_state v2) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v2).
   have Paired:=Prior n.+2 (ActualRegisterLane.ActualRegisterLane.lane_store v2) ltac:(lia) AtChecker.
   have [_ [_ [_ [_ [_ [_ [_ [_ [BusyMode _]]]]]]]]]:=EXMemoryAcceptedOwnerTiming.EXMemoryAcceptedOwnerTiming.accepted_current_owner
    q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Support E0 Accepted.
   have AtEX:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _
    History0 (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have Window:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window (ActualRegisterLane.ActualRegisterLane.lane_store v0)
    by right; rewrite BusyMode.
   have NoTrap:=IMCExceptionEpochAlignment.IMCExceptionEpochAlignment.reached_window choices inputs initial
    Initialize Along Domain _ _ AtEX Window.
   have Clear:=IMCExceptionEventHistory.IMCExceptionEventHistory.quiet v0 v1 v2 Paired NoTrap.
   have Safe:=IMCExceptionReferenceSafe.IMCExceptionReferenceSafe.observed_owner_safe q choices inputs initial n.+2 s1 i2 s2 v2 t2 m2 e2 l2 c2 q2 o2 owner issue r Initialize Domain History Checker FutureAt ltac:(rewrite(MemoryQueueResetReference.MemoryQueueResetReference.normal_reference_reset v2 q);exact Reset2)Member Pattern Clear.
   have Ready:=MemorySuccessfulReferenceSafety.MemorySuccessfulReferenceSafety.safe_same_owner_ready v2 n.+2 t2 m2 owner issue r q Origin Checker FutureAt Member Kind Pattern Safe.
   by rewrite Ready ?orbT.
Qed.
Print Assumptions successful_reference_local_deadline.
End IMCExceptionReferenceDeadline.
