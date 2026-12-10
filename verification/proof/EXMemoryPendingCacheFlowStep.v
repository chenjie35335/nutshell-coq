From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryPendingBusyPipelineStep DUTMemoryBackendCacheConsumption DUTMemoryCacheConsumeIdle DUTMemoryQuietBusyState DUTMemoryPendingResetEquality DUTMemoryQueryAlreadyOutRun.
Module EXMemoryPendingCacheFlowStep.
Theorem backend_clears_cache_credit q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache=None.
Proof.
 move=> History Active.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[state[Root[Width Credit]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit q choices k states tokens stores entry labels cache CacheHistory.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Consumed:=DUTMemoryBackendCacheConsumption.DUTMemoryBackendCacheConsumption.backend_response_consumed view Active.
 have Idle:=DUTMemoryCacheConsumeIdle.DUTMemoryCacheConsumeIdle.consumed_idle view Width Consumed.
 unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance. rewrite Idle. reflexivity.
Qed.
Theorem cache_cpu_preserves_flow q choices initial whole k states tokens stores entry labels cache query output phase previous inputs after_phase after_inputs after_states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices after_phase states after_inputs after_states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
Proof.
 move=> History Old CPU.
 have[Word[QueryEmpty[OutputEmpty Flag]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Old)CPU.
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Word.
 have[Request[Capture[Metadata QueryStep]]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
 have QueryNext:EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=None.
 { rewrite QueryStep QueryEmpty. case(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have OutputNext:EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output=None.
 { unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output. rewrite QueryEmpty OutputEmpty.
   case(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));first reflexivity.
   case(is_zero(Store.acc 3724%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have FlagNext:=DUTMemoryQueryAlreadyOutRun.DUTMemoryQueryAlreadyOutRun.query_none_false_next_false q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History QueryEmpty Flag.
 have InnerCarry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase after_phase previous inputs states after_inputs after_states view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in InnerCarry.
 have FlagCarry:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_carry choices phase after_phase previous inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 change(Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in FlagCarry.
 have FlagAfter:Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false]by rewrite FlagCarry FlagNext.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[state[Root[CacheWidth Credit]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit q choices k states tokens stores entry labels cache CacheHistory.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have NextCPUInner:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2.
 { move=>[c[At Chosen]].
   have NextBusy:is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
   { unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance in At. case Guard:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in At;first discriminate At. exact Guard. }
   have Reset:=DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.next_busy_reset_off view CacheWidth NextBusy.
   rewrite(DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.resets_equal view)(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.cache_inner_reset view)in Reset.
   have BackendZero:is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { case Active:(is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
     have Cleared:=backend_clears_cache_credit q choices initial whole k states tokens stores entry labels cache query output phase previous inputs view History Active.
     rewrite Cleared in At. discriminate At. }
   have Formula:=DUTMemoryBackendCacheResponse.DUTMemoryBackendCacheResponse.response_formula view.
   have BackendWidth:size(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Formula ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have Backend:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.zero_one _ BackendWidth BackendZero.
   have Next:=DUTMemoryQuietBusyState.DUTMemoryQuietBusyState.mode2_no_backend_next view Word Backend.
   rewrite Reset in Next. rewrite InnerCarry. exact Next. }
 have NoNextCPUOther:forall mode,List.In mode[::0;1;3]->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 mode->~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache).
 { move=> mode Modes AfterWord NextCPU.
   have Next:=NextCPUInner NextCPU. rewrite AfterWord in Next.
   destruct Modes as[Same|[Same|[Same|[]]]];subst mode;discriminate Next. }
 constructor.
 - exact(DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices phase after_phase previous inputs states after_inputs after_states view after).
 - exact(DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_width choices phase after_phase previous inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut).
 - move=> c At. rewrite QueryNext in At. discriminate At.
 - move=> c At. rewrite OutputNext in At. discriminate At.
 - left. exact QueryNext.
 - move=> c At. rewrite QueryNext in At. discriminate At.
 - move=> c At. rewrite OutputNext in At. discriminate At.
 - move=> NextCPU. split;first exact(NextCPUInner NextCPU). split;first exact QueryNext. split;first exact OutputNext. exact FlagAfter.
 - move=> Mode. split;first exact QueryNext. split;first exact OutputNext. split;last exact FlagAfter.
   exact(NoNextCPUOther 0(or_introl(erefl _))Mode).
 - move=> Mode. split;first exact QueryNext. split;first exact OutputNext. split;last exact FlagAfter.
   exact(NoNextCPUOther 3(or_intror(or_intror(or_introl(erefl _))))Mode).
 - move=> Mode. split;first exact OutputNext. split;last exact FlagAfter.
   exact(NoNextCPUOther 1(or_intror(or_introl(erefl _)))Mode).
 - move=> c At. rewrite QueryNext in At. discriminate At.
Qed.
Print Assumptions backend_clears_cache_credit.
Print Assumptions cache_cpu_preserves_flow.
End EXMemoryPendingCacheFlowStep.
