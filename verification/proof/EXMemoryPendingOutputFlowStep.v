From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryPendingBackendQuiet DUTMemoryQuietBusyState EXMemoryPendingCPUHandshakeDrain EXMemoryPendingOutputCorrespondence DUTMemorySelectedCPUReadyRun DUTMemoryPendingResetEquality DUTMemoryQueryAlreadyOutRun DUTLSUInnerStateWidth DUTMemoryCPURequestRoute DUTMemoryCacheControl.
Module EXMemoryPendingOutputFlowStep.
Theorem new_cpu_mode2_drains q choices initial_inputs initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->query=None ->~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache) ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output=None /\
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 2.
Proof.
 move=> Initialize History Word QueryNone NoOldCPU[c[At Chosen]].
 have Cases:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance_cases k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache c At.
 destruct Cases as[Old|[Idle[Busy New]]].
 - exfalso. apply NoOldCPU. exists c. exact(conj Old Chosen).
 - subst c.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
   have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have[state[Root[Width Credit]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit _ _ _ _ _ _ _ _ _ CacheHistory.
   rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
   change(is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)in Idle.
   have CacheWord:Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false].
   { have Zero:=@is_zero_zeros _ Idle. rewrite Width in Zero. exact Zero. }
   have Launch:=DUTMemoryCacheControl.DUTMemoryCacheControl.idle_launch_active view CacheWord Busy.
   have Fire:=DUTMemoryCacheControl.DUTMemoryCacheControl.launch_implies_request_fire view Launch.
   change(LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;false])in Chosen.
   have CPU:=DUTMemoryCPURequestRoute.DUTMemoryCPURequestRoute.selected_cpu_request view Chosen Fire.
   have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have Ready:=DUTMemorySelectedCPUReadyRun.DUTMemorySelectedCPUReadyRun.reached_selected_cpu_request_ready choices initial_inputs initial whole k phase previous edge_inputs states view Initialize Reached Chosen Fire.
   have NonIdle:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { rewrite Word. reflexivity. }
   have[held[Held[QueryDone[OutputDone[NextQuery NextOutput]]]]]:=EXMemoryPendingCPUHandshakeDrain.EXMemoryPendingCPUHandshakeDrain.busy_cpu_handshake_drains_pipeline q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History NonIdle QueryNone CPU Ready.
   have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History NoOldCPU.
   have InnerNext:=DUTMemoryQuietBusyState.DUTMemoryQuietBusyState.mode2_no_backend_next view Word Backend.
   have Reset:=DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.next_busy_reset_off view Width Busy.
   rewrite(DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.resets_equal view)(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.cache_inner_reset view)in Reset.
   rewrite Reset in InnerNext. exact(conj NextOutput InnerNext).
Qed.
Theorem output_preserves_flow q choices initial_inputs initial whole k states tokens stores entry labels cache query output phase previous edge_inputs after_phase after_inputs after_states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices after_phase states after_inputs after_states)c:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->output=Some c ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
Proof.
 move=> Initialize History OldFlow OutputAt.
 destruct OldFlow as[InnerWidth FinishWidth OldMatches OldOutputMatches Separate QueryStage OutputStage CacheStage IdleStage PartialStage QueryWaitStage Owned].
 have[Word OldFlag]:=OutputStage c OutputAt.
 have OldQueryNone:query=None.
 { destruct Separate as[QueryNone|OutputNone];first exact QueryNone. rewrite OutputAt in OutputNone. discriminate OutputNone. }
 have NoOldCPU:~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
 { move=> Credit. have[CacheWord[CacheQuery[CacheOutput CacheFlag]]]:=CacheStage Credit. rewrite OutputAt in CacheOutput. discriminate CacheOutput. }
 have Busy:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite Word. reflexivity. }
 pose new_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens.
 pose new_entry:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry.
 pose new_cache:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache.
 pose new_query:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query.
 pose new_output:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output.
 change(EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)new_tokens new_entry new_cache new_query new_output).
 have[Request[Capture[Metadata QueryNext]]]:=EXMemoryPendingBusyPipelineStep.EXMemoryPendingBusyPipelineStep.busy_preserves_pending_query view k tokens entry query Busy.
 have NewQueryNone:new_query=None.
 { unfold new_query. rewrite QueryNext OldQueryNone.
   case(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have NewOutputMatches:EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.corresponds new_entry new_output.
 { exact(EXMemoryPendingOutputCorrespondence.EXMemoryPendingOutputCorrespondence.busy_preserves_output_correspondence q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History Busy OldMatches OldOutputMatches). }
 have InnerCarry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in InnerCarry.
 have FlagCarry:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 change(Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in FlagCarry.
 have FlagNext:=DUTMemoryQueryAlreadyOutRun.DUTMemoryQueryAlreadyOutRun.query_none_false_next_false q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History OldQueryNone OldFlag.
 have FlagAfter:Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
 { rewrite FlagCarry. exact FlagNext. }
 have InnerAfterWidth:=DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices phase after_phase previous edge_inputs states after_inputs after_states view after.
 have FlagAfterWidth:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_width choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 have Backend:=EXMemoryPendingBackendQuiet.EXMemoryPendingBackendQuiet.no_cpu_credit_backend_false q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History NoOldCPU.
 have InnerNext:=DUTMemoryQuietBusyState.DUTMemoryQuietBusyState.mode2_no_backend_next view Word Backend.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have ResetAlias:=ActualResetInputWidth.ActualResetInputWidth.reached_reset_alias view initial whole k Reached.
 have NewOutputTwo:forall d,new_output=Some d ->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2.
 { move=> d At.
   have RawReset:=EXMemoryPendingOutputCorrespondence.EXMemoryPendingOutputCorrespondence.next_output_reset_clear q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view d History At.
   have Reset:is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite(DUTLSUResetEquality.DUTLSUResetEquality.same_reset view)ResetAlias. exact RawReset. }
   rewrite InnerCarry InnerNext Reset. reflexivity. }
 have NewCPUInfo:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit new_cache ->new_output=None /\Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2.
 { move=> Credit.
   have[OutputNone NextTwo]:=new_cpu_mode2_drains q choices initial_inputs initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view Initialize History Word OldQueryNone NoOldCPU Credit.
   split;first exact OutputNone. rewrite InnerCarry. exact NextTwo. }
 constructor.
 - exact InnerAfterWidth.
 - exact FlagAfterWidth.
 - move=> d At. rewrite NewQueryNone in At. discriminate At.
 - exact NewOutputMatches.
 - left. exact NewQueryNone.
 - move=> d At. rewrite NewQueryNone in At. discriminate At.
 - move=> d At. exact(conj(NewOutputTwo d At)FlagAfter).
 - move=> Credit. have[OutputNone AfterTwo]:=NewCPUInfo Credit. exact(conj AfterTwo(conj NewQueryNone(conj OutputNone FlagAfter))).
 - move=> Mode.
   have OutputNone:new_output=None.
   { case At:new_output=>[d|];last reflexivity. have Two:=NewOutputTwo d At. rewrite Two in Mode. discriminate Mode. }
   split;first exact NewQueryNone. split;first exact OutputNone. split;last exact FlagAfter.
   move=> Credit. have[_ Two]:=NewCPUInfo Credit. rewrite Two in Mode. discriminate Mode.
 - move=> Mode.
   have OutputNone:new_output=None.
   { case At:new_output=>[d|];last reflexivity. have Two:=NewOutputTwo d At. rewrite Two in Mode. discriminate Mode. }
   split;first exact NewQueryNone. split;first exact OutputNone. split;last exact FlagAfter.
   move=> Credit. have[_ Two]:=NewCPUInfo Credit. rewrite Two in Mode. discriminate Mode.
 - move=> Mode.
   have OutputNone:new_output=None.
   { case At:new_output=>[d|];last reflexivity. have Two:=NewOutputTwo d At. rewrite Two in Mode. discriminate Mode. }
   split;first exact OutputNone. split;last exact FlagAfter.
   move=> Credit. have[_ Two]:=NewCPUInfo Credit. rewrite Two in Mode. discriminate Mode.
 - move=> d At. rewrite NewQueryNone in At. discriminate At.
Qed.
Print Assumptions new_cpu_mode2_drains.
Print Assumptions output_preserves_flow.
End EXMemoryPendingOutputFlowStep.
