From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingLaunchInvariant EXMemoryPendingQueryCorrespondence DUTMemoryQueryLaunchStep DUTMemoryQueryCaptureFaultClear ActualResetInputWidth.
Module EXMemoryPendingQueryEntry.
Theorem captured_query_enters_same_owner q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)c:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=Some c ->
 exists id e,
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=k /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token c=Some id /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c=k /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None /\
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1.
Proof.
 move=> Whole Initialize Along Run History Active Recorded.
 have Reset:=EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.next_query_reset_clear q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view c History Recorded.
 have PF:=DUTMemoryQueryCaptureFaultClear.DUTMemoryQueryCaptureFaultClear.capture_no_page_fault view Active.
 have Request:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Active.
 have Idle:=DUTLSURequestIdleState.DUTLSURequestIdleState.request_requires_idle_state view Request.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root Width]]:=DUTMemoryQueryLaunchStep.DUTMemoryQueryLaunchStep.history_inner_width _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Word:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
 { have Zero:=@is_zero_zeros _ Idle. rewrite Width in Zero. exact Zero. }
 have[id[e[Slot[Metadata[Captured[Cycle[Source[NextEX NextWB]]]]]]]]:=EXMemoryPendingLaunchInvariant.EXMemoryPendingLaunchInvariant.launch_pending_owner q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view Whole Initialize Along Run History Word Request PF Reset.
 have InnerNext:=DUTMemoryQueryLaunchStep.DUTMemoryQueryLaunchStep.trace_capture_next_inner q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History Active.
 have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have ResetAlias:=ActualResetInputWidth.ActualResetInputWidth.reached_reset_alias view initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k Current.
 rewrite(DUTLSUResetEquality.DUTLSUResetEquality.same_reset view)ResetAlias Reset in InnerNext.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query in Recorded.
 case Flag:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in Recorded;first discriminate Recorded.
 change ((if is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then query else Some(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.Capture k(ActualRegisterLane.ActualRegisterLane.lane_store view)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)))=Some c)in Recorded.
 rewrite Active in Recorded. inversion Recorded;subst c.
 exists id,e. split;first exact Metadata. split;first exact Captured. split;first exact Cycle. split;first exact Source.
 split;first exact Slot. split;first reflexivity. split;first reflexivity. split;first exact NextEX. split;[exact NextWB|exact InnerNext].
Qed.
Print Assumptions captured_query_enters_same_owner.
End EXMemoryPendingQueryEntry.
