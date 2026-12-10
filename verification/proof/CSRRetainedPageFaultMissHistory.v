From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRRetainedPageFaultMissStep CSRRetainedPageFaultNonLSU EXMemoryPendingMissNoHit EXMemoryWalkerPhaseValidity DUTMemoryRequestPipelineInitialFaultClear.
Module CSRRetainedPageFaultMissHistory.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem execution_miss_no_hit q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Initialize Along E Miss.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[Width[Other[Credit Output]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have State:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have R:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in R. exact(Some_inj R). }
 subst state.
 change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))query)in Credit.
 case Zero:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have Hit:=CSRRetainedPageFaultNonLSU.CSRRetainedPageFaultNonLSU.empty_query_no_hit view Zero. by rewrite Hit.
 - unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in Credit. rewrite Zero in Credit.
   destruct Credit as[c At].
   exact(EXMemoryPendingMissNoHit.EXMemoryPendingMissNoHit.execution_miss_query_no_hit q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E c At Miss).
Qed.
Theorem execution_miss_faults_clear q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along E.
 destruct E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior Prefix NextHistory];move=>Miss.
 - exact(DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_fault_clear choices initial_inputs initial _ first_inputs first_states first_view First).
 - have[Need Out]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_control_widths q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache query output Prior.
   have[a[b[c[Mode Good]]]]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_valid_phase q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache query output Prior.
   have Carry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
   have NextMiss:DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))=true by rewrite -Carry.
   have Cases:=DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.actual_next_miss_predecessor v0 a b c Need Out Mode Good NextMiss.
   have NoHit:is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true.
   { destruct Cases as[OldMiss|[Idle NoHit]];last exact NoHit.
     exact(execution_miss_no_hit q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior OldMiss). }
   have[Load Store]:=CSRRetainedPageFaultMissStep.CSRRetainedPageFaultMissStep.next_miss_fields_clear v0 a b c Need Out Mode NoHit NextMiss.
   split.
   + by rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault)Load.
   + by rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault)Store.
Qed.
Print Assumptions execution_miss_no_hit.
Print Assumptions execution_miss_faults_clear.
End CSRRetainedPageFaultMissHistory.
