From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowInvariant DUTMemoryDirectLaunchRun DUTMemorySelectedCPUReadyRun DUTMemoryPendingResetEquality DUTMemoryCacheControl DUTMemoryCPURequestRoute DUTMemoryQueryAlreadyOutRun DUTLSUInnerStateWidth.
Module EXMemoryPendingIdleFlowStep.
Theorem new_cpu_next_inner_two q choices initial_inputs initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 output=None ->~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache) ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 2.
Proof.
 move=> Initialize History Empty NoOldCPU[c[At Chosen]].
 have Cases:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance_cases k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache c At.
 destruct Cases as[Old|[Idle[Busy New]]].
 - exfalso. apply NoOldCPU. exists c. exact(conj Old Chosen).
 - subst c.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
   have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have[state[Root[Width Credit]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit _ _ _ _ _ _ _ _ _ CacheHistory.
   rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
   change(is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)in Idle.
   have Word:Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false].
   { have Zero:=@is_zero_zeros _ Idle. rewrite Width in Zero. exact Zero. }
   have Launch:=DUTMemoryCacheControl.DUTMemoryCacheControl.idle_launch_active view Word Busy.
   have Fire:=DUTMemoryCacheControl.DUTMemoryCacheControl.launch_implies_request_fire view Launch.
   change(LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;false])in Chosen.
   have CPU:=DUTMemoryCPURequestRoute.DUTMemoryCPURequestRoute.selected_cpu_request view Chosen Fire.
   have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have Ready:=DUTMemorySelectedCPUReadyRun.DUTMemorySelectedCPUReadyRun.reached_selected_cpu_request_ready choices initial_inputs initial whole k phase previous edge_inputs states view Initialize Reached Chosen Fire.
   have InnerNext:=DUTMemoryDirectLaunchRun.DUTMemoryDirectLaunchRun.cpu_handshake_next_inner q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History Empty CPU Ready.
   have Reset:=DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.next_busy_reset_off view Width Busy.
   rewrite(DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.resets_equal view)(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.cache_inner_reset view)in Reset.
   rewrite Reset in InnerNext. exact InnerNext.
Qed.
Theorem idle_preserves_flow q choices initial_inputs initial whole k states tokens stores entry labels cache query output phase previous edge_inputs after_phase after_inputs after_states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices after_phase states after_inputs after_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
Proof.
 move=> Initialize History OldFlow Word CaptureZero.
 destruct OldFlow as[InnerWidth FinishWidth OldMatches OldOutputMatches Separate QueryStage OutputStage CacheStage IdleStage PartialStage QueryWaitStage Owned].
 have[OldQueryNone[OldOutputNone[OldNoCPU OldFlag]]]:=IdleStage Word.
 pose new_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens.
 pose new_entry:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry.
 pose new_cache:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache.
 pose new_query:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query.
 pose new_output:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output.
 change(EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)new_tokens new_entry new_cache new_query new_output).
 have NewQueryNone:new_query=None.
 { unfold new_query,EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query. rewrite OldQueryNone CaptureZero.
   case(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have NewOutputNone:new_output=None.
 { unfold new_output,EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output. rewrite OldQueryNone OldOutputNone.
   case(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
   case(is_zero(Store.acc 3724%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have InnerCarry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in InnerCarry.
 have FlagCarry:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 change(Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in FlagCarry.
 have FlagNext:=DUTMemoryQueryAlreadyOutRun.DUTMemoryQueryAlreadyOutRun.query_none_false_next_false q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History OldQueryNone OldFlag.
 have FlagAfter:Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
 { rewrite FlagCarry. exact FlagNext. }
 have InnerAfterWidth:=DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices phase after_phase previous edge_inputs states after_inputs after_states view after.
 have FlagAfterWidth:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_width choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 have NewCPUAfterTwo:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit new_cache ->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2.
 { move=> Credit. rewrite InnerCarry.
   exact(new_cpu_next_inner_two q choices initial_inputs initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view Initialize History OldOutputNone OldNoCPU Credit). }
 constructor.
 - exact InnerAfterWidth.
 - exact FlagAfterWidth.
 - move=> c At. rewrite NewQueryNone in At. discriminate At.
 - move=> c At. rewrite NewOutputNone in At. discriminate At.
 - left. exact NewQueryNone.
 - move=> c At. rewrite NewQueryNone in At. discriminate At.
 - move=> c At. rewrite NewOutputNone in At. discriminate At.
 - move=> Credit. exact(conj(NewCPUAfterTwo Credit)(conj NewQueryNone(conj NewOutputNone FlagAfter))).
 - move=> Mode. split;first exact NewQueryNone. split;first exact NewOutputNone. split;last exact FlagAfter.
   move=> Credit. have Two:=NewCPUAfterTwo Credit. rewrite Two in Mode. discriminate Mode.
 - move=> Mode. split;first exact NewQueryNone. split;first exact NewOutputNone. split;last exact FlagAfter.
   move=> Credit. have Two:=NewCPUAfterTwo Credit. rewrite Two in Mode. discriminate Mode.
 - move=> Mode. split;first exact NewOutputNone. split;last exact FlagAfter.
   move=> Credit. have Two:=NewCPUAfterTwo Credit. rewrite Two in Mode. discriminate Mode.
 - move=> c At. rewrite NewQueryNone in At. discriminate At.
Qed.
Print Assumptions new_cpu_next_inner_two.
Print Assumptions idle_preserves_flow.
End EXMemoryPendingIdleFlowStep.
