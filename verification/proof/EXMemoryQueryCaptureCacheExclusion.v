From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryRequestPipelineTrace DUTMemoryDirectLaunchRun DUTMemoryCPURequestRoute DUTMemoryCacheControl.
Module EXMemoryQueryCaptureCacheExclusion.
Theorem no_new_cpu_credit q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 ~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 ~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache).
Proof.
 move=> History NoOldCPU NoCPU[c[At Chosen]].
 have Cases:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance_cases k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache c At.
 destruct Cases as[Old|[Idle[Busy New]]].
 - apply NoOldCPU. exists c. exact(conj Old Chosen).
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
   rewrite NoCPU in CPU. discriminate CPU.
Qed.
Theorem capture_no_cpu_request q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 output=None ->is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> History Empty Active.
 case CPU:(is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have[Request[Mode Bypass]]:=DUTMemoryDirectLaunchRun.DUTMemoryDirectLaunchRun.output_none_cpu_selects_direct q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History Empty CPU.
 have Disabled:=DUTMemoryDirectLaunchControls.DUTMemoryDirectLaunchControls.direct_no_query_capture view Mode.
 rewrite Disabled in Active. discriminate Active.
Qed.
Theorem capture_no_new_cpu_credit q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 output=None ->~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 ~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache).
Proof.
 move=> History Empty NoOldCPU Active.
 exact(no_new_cpu_credit q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History NoOldCPU(capture_no_cpu_request q choices initial whole k states tokens stores entry labels cache query output phase previous edge_inputs view History Empty Active)).
Qed.
Print Assumptions no_new_cpu_credit.
Print Assumptions capture_no_new_cpu_credit.
End EXMemoryQueryCaptureCacheExclusion.
