From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRRetainedPageFaultNextMode CSRPendingQueryLsuSource DUTMemoryRequestPipelineFaultHitHold DUTLSUSATPRoute EXMemoryWalkerPhaseValidity DUTMemoryRequestPipelineInitialFaultClear.
Module CSRRetainedPageFaultIdleHit.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem execution_query_lsu_source q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 move=>Initialize Along E Active.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[Width[Other[Credit Output]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have State:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have R:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in R. exact(Some_inj R). }
 subst state.
 change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))query)in Credit.
 unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in Credit. rewrite Active in Credit. destruct Credit as[c At].
 exact(CSRPendingQueryLsuSource.CSRPendingQueryLsuSource.current_query_has_lsu_source q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view c Initialize Along History Flow At).
Qed.
Theorem execution_idle_fault_hit q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 (Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]\/Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Initialize Along E.
 destruct E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior Prefix NextHistory];move=>Idle Fault Query.
 - have[Load Store]:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_fault_clear choices initial_inputs initial _ first_inputs first_states first_view First.
   destruct Fault as[LF|SF];[rewrite Load in LF;discriminate LF|rewrite Store in SF;discriminate SF].
 - have Earlier:=Prior.
   destruct Prior as[initial_inputs first_inputs first_states first_view First FirstPrefix FirstHistory|n0 older0 j0 t0 j1 t1 ts0 ss0 en0 ls0 ca0 qu0 ou0 before middle Past MiddlePrefix MiddleHistory].
   + have[Load Store]:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_next_fault_clear choices initial_inputs initial _ first_inputs first_states first_view First.
     rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices _ _ _ _ _ _ _ first_view v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault)(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices _ _ _ _ _ _ _ first_view v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault)in Fault.
     destruct Fault as[LF|SF];[rewrite Load in LF;discriminate LF|rewrite Store in SF;discriminate SF].
   + have QueryHold:=DUTMemoryRequestPipelineFaultQueryHold.DUTMemoryRequestPipelineFaultQueryHold.current_fault_live_query_holds choices _ _ _ _ _ _ _ _ _ _ before middle v1 Fault Query.
     have PreviousQuery:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=false by rewrite -QueryHold.
     have FU:=execution_query_lsu_source q choices inputs initial _ _ _ _ middle _ _ _ _ _ _ _ Initialize Along Earlier PreviousQuery.
     have Satp:=DUTLSUSATPRoute.DUTLSUSATPRoute.live_query_lsu_satp_holds choices _ _ _ _ _ _ _ _ _ _ before middle v1 FU Query.
     have HitHold:=DUTMemoryRequestPipelineFaultHitHold.DUTMemoryRequestPipelineFaultHitHold.fault_live_same_satp_hit_holds choices _ _ _ _ _ _ _ _ _ _ before middle v1 Fault Query Satp.
     rewrite HitHold.
     case NoHit:(is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store middle)));last reflexivity.
     have[Need Out]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_control_widths q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)_ _ _ _ middle _ _ _ _ _ _ _ Earlier.
     have[a[b[c[Mode Good]]]]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_valid_phase q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)_ _ _ _ middle _ _ _ _ _ _ _ Earlier.
     have NextFault:=Fault.
     rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices _ _ _ _ _ _ _ middle v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault)(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices _ _ _ _ _ _ _ middle v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault)in NextFault.
     have NextMode:=CSRRetainedPageFaultNextMode.CSRRetainedPageFaultNextMode.fault_next_five_fields middle a b c Need Out Mode NoHit NextFault.
     rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices _ _ _ _ _ _ _ middle v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState)NextMode in Idle. discriminate Idle.
Qed.
Print Assumptions execution_query_lsu_source.
Print Assumptions execution_idle_fault_hit.
End CSRRetainedPageFaultIdleHit.
