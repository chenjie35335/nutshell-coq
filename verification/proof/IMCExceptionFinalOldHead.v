From NutProof Require IMCExceptionHeadSingleton IMCExceptionEpochAlignment IMCExceptionTargetQueue.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCLegalInstructionDomain EXMemoryObservedOldHead EXMemoryReportExecutionAncestorHeadTransport EXMemoryReportExecutionAncestorResetFacts.
Module IMCExceptionFinalOldHead.
Section Enabled.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem write_enabled_old_head inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) (Nat.pred k) ->
 Store.acc 8462%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue captured old,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) old (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=[::Some captured] /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue.
Proof.
 move=> Initialize Along Domain Startup Prior Quiet Execution Enabled.
 have PendingSupport:=IMCExceptionEpochAlignment.IMCExceptionEpochAlignment.memory_windows choices inputs initial Initialize Along Domain.
 destruct(IMCExceptionTargetQueue.IMCExceptionTargetQueue.write_enabled_target_queue k view inputs initial tokens stores entry labels cache query output Initialize Along Domain Startup Quiet Execution Enabled)
 as[owner[issue[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[Slot[PE1[Time[At[At1[Entry1[Token[Kind[Mode[Backend[Gate[ReportReset[Normal Chain]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 have Previous:Nat.le r (Nat.pred k) by destruct Time as[Earlier|Earlier];lia.
 have[Singleton Accepted]:=IMCExceptionHeadSingleton.IMCExceptionHeadSingleton.report_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial Initialize Along Domain (Nat.pred k) Prior (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1) captured Previous PE1 Entry1 Mode Normal(proj1 Gate).
 destruct Chain as[[Offset Anc]|[Offset[Anc Partial]]].
 - have[old[First Last]]:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.two_links _ _ _ _ _ _ Anc.
   have Head:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.two_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial Initialize Along PendingSupport _ old _ captured owner First Last Accepted Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
 - have[middle[old[First[Second Last]]]]:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.three_links _ _ _ _ _ _ Anc.
   have Head:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.three_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial Initialize Along PendingSupport _ middle old _ captured owner First Second Last Accepted Partial Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
Qed.
Theorem read_enabled_old_head inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCExceptionEventHistory.IMCExceptionEventHistory.prefix choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) (Nat.pred k) ->
 Store.acc 8462%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue captured old,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) old (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=[::Some captured] /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\ stores owner=Some issue.
Proof.
 move=> Initialize Along Domain Startup Prior Quiet Execution Enabled.
 have PendingSupport:=IMCExceptionEpochAlignment.IMCExceptionEpochAlignment.memory_windows choices inputs initial Initialize Along Domain.
 destruct(IMCExceptionTargetQueue.IMCExceptionTargetQueue.read_enabled_target_queue k view inputs initial tokens stores entry labels cache query output Initialize Along Domain Startup Quiet Execution Enabled)
 as[owner[issue[r[old1[samples1[past1[tokens1[stores1[entry1[labels1[cache1[query1[output1[pv1[captured[Slot[PE1[Time[At[At1[Entry1[Token[Kind[Mode[Backend[Gate[ReportReset[Normal Chain]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 have Previous:Nat.le r (Nat.pred k) by destruct Time as[Earlier|Earlier];lia.
 have[Singleton Accepted]:=IMCExceptionHeadSingleton.IMCExceptionHeadSingleton.report_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial Initialize Along Domain (Nat.pred k) Prior (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv1 tokens1 stores1 entry1 labels1 cache1 query1 output1) captured Previous PE1 Entry1 Mode Normal(proj1 Gate).
 destruct Chain as[[Offset Anc]|[Offset[Anc Partial]]].
 - have[old[First Last]]:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.two_links _ _ _ _ _ _ Anc.
   have Head:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.two_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial Initialize Along PendingSupport _ old _ captured owner First Last Accepted Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
 - have[middle[old[First[Second Last]]]]:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.three_links _ _ _ _ _ _ Anc.
   have Head:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.three_link_old_singleton MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial Initialize Along PendingSupport _ middle old _ captured owner First Second Last Accepted Partial Singleton Slot.
   exists owner,issue,captured,old. exact(conj Last(conj Head(conj Token(conj Slot At)))).
Qed.
End Enabled.
End IMCExceptionFinalOldHead.
