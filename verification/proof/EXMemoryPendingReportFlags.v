From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryReportFlagLiveStep EXMemoryPendingReportFlagCases EXMemoryExecutionReset EXMemoryReportJointFlags EXMemoryPendingFlowExecution.
Module EXMemoryPendingReportFlags.
Definition pending_live(source:Store.t):Prop:=
 (Store.acc 45243%num source=from_nat 2 1 \/Store.acc 45243%num source=from_nat 2 2) ->DUTMemoryReportFlagLiveStep.DUTMemoryReportFlagLiveStep.live source.
Theorem same_execution_pending_flags q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 pending_live(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize Along Execution.
 induction Execution as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Execution IH Prefix NextHistory].
 - move=>[Mode|Mode];
   have[_[Idle Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view First;
   rewrite Idle in Mode;discriminate Mode.
 - move=> Pending.
   have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
   have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Execution.
   have[Response Cases]:=EXMemoryPendingReportFlagCases.EXMemoryPendingReportFlagCases.next_waiting_cases q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry labels cache query output _ _ _ v0 _ _ _ v1 History Flow Pending.
   have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry _ _ _ _ _ _ _ _ v0 v1 DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
   change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))in Carry.
   have Busy:is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))=false.
   { rewrite -Carry. destruct Pending as[One|Two];[rewrite One|rewrite Two];reflexivity. }
   have Reset:=EXMemoryExecutionReset.EXMemoryExecutionReset.next_busy_reset_clear q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 s0 v0 tokens stores entry labels cache query output Execution Busy.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
   have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
   have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
   have[state[Root[[r[w[Read Write]]] Owned]]]:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.current_flags_owned _ _ _ _ _ _ Joint.
   rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)in Root. injection Root as Same. subst state.
   have NextLive:DUTMemoryReportFlagLiveStep.DUTMemoryReportFlagLiveStep.live(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)).
   { destruct Cases as[Request|Waiting].
     - exact(DUTMemoryReportFlagLiveStep.DUTMemoryReportFlagLiveStep.request_next_live v0 r w Read Write Reset Response Request).
     - apply(DUTMemoryReportFlagLiveStep.DUTMemoryReportFlagLiveStep.next_live v0 r w Read Write Reset Response). right. exact(IH Waiting). }
   have CR:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.carry v1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have CW:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.carry v1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   unfold DUTMemoryReportFlagLiveStep.DUTMemoryReportFlagLiveStep.live. cbn[DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg]in CR,CW. rewrite CR CW. exact NextLive.
Qed.
Print Assumptions same_execution_pending_flags.
End EXMemoryPendingReportFlags.
