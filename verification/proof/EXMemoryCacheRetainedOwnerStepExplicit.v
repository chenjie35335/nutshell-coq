From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCacheRetainedOwnerOrigin DUTMemoryPendingResetEquality DUTMemoryCacheClientControl DUTMemoryCacheControl DUTMemoryCPURequestRoute DUTMemoryRequestReportCapture DUTMemoryDirectLaunchRun DUTLSUWaitingReportHold EXMemoryPendingFlowOwner.
Module EXMemoryCacheRetainedOwnerStepExplicit.
Theorem busy_next_reset_clear q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 /\
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> History Busy.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[state[Root[Width Valid]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit _ _ _ _ _ _ _ _ _ CacheHistory.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Reset:=DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.next_busy_reset_off view Width Busy.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 rewrite(DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.resets_equal view)(DUTMemoryPendingResetEquality.DUTMemoryPendingResetEquality.reached_cache_reset view initial whole k Reached)in Reset.
 exact(conj Width Reset).
Qed.
Theorem direct_capture_owner q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists e id issue,
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\ id<k /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=k /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=ActualRegisterLane.ActualRegisterLane.lane_store view.
Proof.
 move=> Initialize Along History Request Reset.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)Initialize Along Reached.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have[id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner view tokens Valid Idle Request.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound _ _ _ _ _ _ Origin Slot.
 have[issue Recorded]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ Origin id Slot.
 have Capture:=DUTMemoryRequestReportCapture.DUTMemoryRequestReportCapture.request_has_capture view Request.
 case Read:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Capture.
 - have Write:is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { case Bit:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Capture;last exact Bit. discriminate Capture. }
   exists(EXMemoryReportJointHistory.EXMemoryReportJointHistory.Capture k true(ActualRegisterLane.ActualRegisterLane.lane_store view)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)),id,issue.
   split;first by unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance;rewrite Reset Read Write.
   cbn[EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store].
   exact(conj Slot(conj Recorded(conj Bound(conj erefl erefl)))).
 - exists(EXMemoryReportJointHistory.EXMemoryReportJointHistory.Capture k false(ActualRegisterLane.ActualRegisterLane.lane_store view)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)),id,issue.
   split;first by unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance;rewrite Reset Read.
   cbn[EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store].
   exact(conj Slot(conj Recorded(conj Bound(conj erefl erefl)))).
Qed.
Theorem advance_retained q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.retained q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k stores entry cache ->
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.retained q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k.+1
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store view)stores)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache).
Proof.
 move=> Initialize Along Execution Flow IH c At Chosen.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have NextBusy:is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
 { unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance in At.
   case Busy:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))in At;last exact Busy. discriminate At. }
 have[Width Reset]:=busy_next_reset_clear q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view History NextBusy.
 have Cases:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance_cases _ _ _ _ _ At.
 destruct Cases as[Old|[Idle[Busy New]]].
 - have[e[id[issue[Entry[Token[Recorded[IdBound[Age[CaptureAge Origin]]]]]]]]]:=IH c Old Chosen.
   have Credit:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
   { exists c. exact(conj Old Chosen). }
   have[Word _]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)Credit.
   have NonIdle:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Word.
   have Metadata:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_capture_hold view k tokens entry NonIdle.
   exists e,id,issue. split.
   + rewrite Metadata Reset. exact Entry.
   + { split;first exact Token. split.
   + rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores id(ltn_trans IdBound Age)). exact Recorded.
     + exact(conj IdBound(conj(ltn_trans Age(ltnSn k))(conj CaptureAge Origin))). }
 - subst c.
   change(LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 2 0)in Chosen.
   change(is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)in Idle.
   have Word:Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false].
   { have Zero:=@is_zero_zeros _ Idle. rewrite Width in Zero. exact Zero. }
   have Launch:=DUTMemoryCacheControl.DUTMemoryCacheControl.idle_launch_active view Word Busy.
   have Fire:=DUTMemoryCacheControl.DUTMemoryCacheControl.launch_implies_request_fire view Launch.
   have CPU:=DUTMemoryCPURequestRoute.DUTMemoryCPURequestRoute.selected_cpu_request view Chosen Fire.
   case OutputAt:output=>[pending|].
   + have[id[issue[e[Recorded[Entry[Token[PendingToken[Cycle Source]]]]]]]]:=EXMemoryPendingFlowOwner.EXMemoryPendingFlowOwner.pending_same_instruction q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view pending Initialize Along History Flow(or_intror OutputAt).
     have[Inner Flag]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.output_stage _ _ _ _ _ _ Flow)pending OutputAt.
     have NonIdle:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Inner.
     have Metadata:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_capture_hold view k tokens entry NonIdle.
     have NextEntry:EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e by rewrite Metadata Reset Entry.
     have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
     have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
     have QueueHistory:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ CacheHistory.
     have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ QueueHistory.
     have Age:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_earlier _ _ _ _ _ _ Joint e Entry.
     have Witness:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness _ _ _ _ _ _ Joint e Entry.
     have IdBound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound _ _ _ _ Witness Token.
     have CurrentBound:=ltn_trans IdBound Age.
     exists e,id,issue. split;first exact NextEntry. split;first exact Token. split.
     * rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores id CurrentBound). exact Recorded.
     * split;first exact CurrentBound. split;first exact(ltnSn k). split;first exact(ltnW Age).
       exists older,edge_inputs,states,tokens,stores,entry,labels,cache,query,output,view.
       split;first exact Execution. split;first reflexivity. split;first exact Fire. split;first exact Chosen. split;first exact CPU. split;first exact NextEntry.
       right. exists pending. exact(conj OutputAt(conj(Logic.eq_trans Token(Logic.eq_sym PendingToken))(conj Cycle Source))).
   + have[Request[Mode Bypass]]:=DUTMemoryDirectLaunchRun.DUTMemoryDirectLaunchRun.output_none_cpu_selects_direct q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view History OutputAt CPU.
     have[e[id[issue[NextEntry[Token[Recorded[IdBound[Cycle Source]]]]]]]]:=direct_capture_owner q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view Initialize Along History Request Reset.
     exists e,id,issue. split;first exact NextEntry. split;first exact Token. split.
     * rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores id IdBound). exact Recorded.
     * split;first exact IdBound. split;first exact(ltnSn k). split;first by rewrite Cycle leqnn.
       exists older,edge_inputs,states,tokens,stores,entry,labels,cache,query,output,view.
       split;first exact Execution. split;first reflexivity. split;first exact Fire. split;first exact Chosen. split;first exact CPU. split;first exact NextEntry.
       left. exact(conj OutputAt(conj Request(conj Cycle Source))).
Qed.
Print Assumptions busy_next_reset_clear.
Print Assumptions direct_capture_owner.
Print Assumptions advance_retained.
End EXMemoryCacheRetainedOwnerStepExplicit.
