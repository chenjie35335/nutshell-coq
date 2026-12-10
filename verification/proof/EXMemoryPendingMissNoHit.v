From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute.
From NutProof Require DUTMemoryWalkerMissPredecessor DUTMemoryQueryCaptureIdle EXMemorySurvivingQueryHitHold DUTMemoryProductiveWalkerStep.
Module EXMemoryPendingMissNoHit.
Theorem execution_miss_query_no_hit q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 forall c,query=Some c ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Initialize Along E.
 induction E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior IH Prefix NextHistory];move=>captured Recorded Miss.
 - discriminate Recorded.
 - have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior.
   have[Earlier|[Active[NextCredit New]]]:=EXMemoryRequestPipelineWitness.EXMemoryRequestPipelineWitness.query_cases n(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query captured Recorded.
   + have[Need Out]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_control_widths q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache query output Prior.
     have[a[b[c[Mode Good]]]]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_valid_phase q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache query output Prior.
     have Carry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
     have NextMiss:DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))=true by rewrite -Carry.
     have[OldMiss|[Idle NoHit]]:=DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.actual_next_miss_predecessor v0 a b c Need Out Mode Good NextMiss.
     * have OldNoHit:=IH captured Earlier OldMiss.
       have Held:=EXMemorySurvivingQueryHitHold.EXMemorySurvivingQueryHitHold.surviving_query_hit_holds q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output captured captured i1 s1 v1 Initialize Along Prior Earlier Recorded.
       by rewrite Held.
     * have Held:=EXMemorySurvivingQueryHitHold.EXMemorySurvivingQueryHitHold.surviving_query_hit_holds q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output captured captured i1 s1 v1 Initialize Along Prior Earlier Recorded.
       by rewrite Held.
   + destruct query as[c|]eqn:CurrentQuery.
     * have Stage:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_stage _ _ _ _ _ _ Flow)c(erefl _).
       have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false by destruct Stage as[Mode|Mode];rewrite Mode.
       have[_[NoCapture Rest]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query v0 n tokens entry(Some c)Busy.
       rewrite NoCapture in Active. discriminate Active.
     * have NextIdle:=DUTMemoryQueryCaptureIdle.DUTMemoryQueryCaptureIdle.new_query_starts_idle q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache None output Prior(erefl _)Active.
       have Carry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
       rewrite Carry NextIdle in Miss. discriminate Miss.
Qed.
Theorem successful_transfer_not_walker_miss q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Initialize Along E Capture.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[QWidth[OWidth[QCredit OCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as SameState. subst state.
 have Active:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.output_capture_needs_query view Capture.
 change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))query)in QCredit.
 unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QCredit. rewrite Active in QCredit.
 destruct QCredit as[c Query].
 case Miss:(DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have NoHit:=execution_miss_query_no_hit q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E c Query Miss.
 have[p0[p1[older[i0[s0[i1[before[prev PrevFU]]]]]]]]:=Window c Query.
 have Returning:=DUTMemoryProductiveWalkerStep.DUTMemoryProductiveWalkerStep.successful_no_hit_returning choices p1(LoFormalExpr.LoFormalExpr.Cycle k)s0 i1 previous edge_inputs states prev view NoHit Capture.
 rewrite Returning in Miss. discriminate Miss.
Qed.
Theorem successful_transfer_phase_cases q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 \/
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 \/
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4 \/
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 5).
Proof.
 move=>Initialize Along E Capture.
 have NoMiss:=successful_transfer_not_walker_miss q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Capture.
 have[a[b[c[Mode Good]]]]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_valid_phase q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 rewrite Mode in NoMiss.
 destruct a,b,c;cbn[DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss DUTMemoryWalkerMissPhaseMath.DUTMemoryWalkerMissPhaseMath.miss3]in NoMiss;try discriminate Good;try discriminate NoMiss.
 all: first[left;exact Mode|right;left;exact Mode|right;right;left;exact Mode|right;right;right;exact Mode].
Qed.
Print Assumptions execution_miss_query_no_hit.
Print Assumptions successful_transfer_not_walker_miss.
Print Assumptions successful_transfer_phase_cases.
End EXMemoryPendingMissNoHit.
