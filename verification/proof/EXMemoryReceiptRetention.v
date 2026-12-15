From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryBackendQueueCapacity MemoryQueueFetchBlocked MemoryQueueReferenceCountStep MemoryQueueReferenceDequeue EXMemoryReportQueueHistory.
Module EXMemoryReceiptRetention.









Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
(* This is a branch on an actual accepted receipt, not an assumption that the
   FIFO is nonfull. Its label and origin come from the very same execution. *)
Theorem backend_accepted_label q choices inputs initial k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists credit e id issue,
 cache=Some credit /\ entry=Some e /\ NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit e /\
 (EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)=q ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true -> List.In(Some e)labels).
Proof.
 move=>Initialize Along E Backend.
 have[credit[e[id[issue[Cache[Entry[Token[Recorded[Origin Transition]]]]]]]]]:=EXMemoryBackendQueueCapacity.EXMemoryBackendQueueCapacity.backend_queue_transition q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 exists credit,e,id,issue. split;first exact Cache. split;first exact Entry.
 split;first exact Token. split;first exact Recorded. split;first exact Origin.
 move=>Kind Accepted Normal.
 have[n[old[i0[s0[ptokens[pstores[pentry[oldlabels[pcache[pquery[poutput[before[Offset[Prior[Bound[Acceptance Labels]]]]]]]]]]]]]]]]:=Transition Kind.
 have Room:size oldlabels<2 by rewrite <-Acceptance;exact Accepted.
 rewrite Normal Room in Labels. rewrite Labels.
 apply List.in_or_app. right;left;reflexivity.
Qed.
(* One reference-not-ready edge retains every old label. Enqueue may append a
   new capture; it cannot replace an old one. Reset is kept as a separate case. *)
Theorem not_ready_retains_member q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 labels next_entry retained:
 NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=false ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true ->
 List.In retained labels ->
 List.In retained(NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))next_entry labels).
Proof.
 move=>NotReady Normal Member.
 have NoDequeue:=@MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.not_ready_no_dequeue q choices p0 p1 older i0 s0 i1 s1 before after NotReady.
 unfold NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels. rewrite Normal NoDequeue.
 apply List.in_or_app. left;exact Member.
Qed.
(* At a fetch-blocked deadline the receipt is either preceded by a real
   reference queue-ready event, or its very same label remains in the actual
   two-successor history. No blocked edge is counted as a drain. *)
Theorem blocked_deadline_report_or_retained q choices k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels retained next_inputs next_states
 (next:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states next_inputs next_states)
 last_inputs last_states
 (last:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)next_states last_inputs last_states):
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels ->
 List.In retained labels ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states next_inputs false=Some next_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]next_states last_inputs false=Some last_states ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state next))=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state last))=true ->
 NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store last)=true ->
 NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store next)=true \/
 exists next_tokens next_stores next_entry next_labels last_tokens last_stores last_entry last_labels,
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k.+1 next_states next_tokens next_stores next_entry next_labels /\
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k.+2 last_states last_tokens last_stores last_entry last_labels /\
 List.In retained next_labels /\ List.In retained last_labels /\
 exists suffix,last_labels=next_labels++suffix.
Proof.
 move=>History Member Run1 Run2 Normal1 Normal2 Blocked.
 case Ready:(NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store next));first by left.
 right.
 pose t1:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens.
 pose m1:=EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)stores.
 pose e1:=NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry.
 pose l1:=NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state next))e1 labels.
 pose t2:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store next)t1.
 pose m2:=EXFunctionHistory.EXFunctionHistory.record_issue k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store next)m1.
 pose e2:=NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store next)t1 e1.
 pose l2:=NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state last))e2 l1.
 have H1:NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k.+1 next_states t1 m1 e1 l1.
 { exact(NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next q choices k previous edge_inputs states next_inputs next_states tokens stores entry labels view next History Run1). }
 have H2:NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k.+2 last_states t2 m2 e2 l2.
 { exact(NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next q choices k.+1 states next_inputs next_states last_inputs last_states t1 m1 e1 l1 next last H1 Run2). }
 have In1:List.In retained l1.
 { exact(not_ready_retains_member q choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous edge_inputs states next_inputs next_states view next labels e1 retained Ready Normal1 Member). }
 have [NotReady _]:=MemoryQueueFetchBlocked.MemoryQueueFetchBlocked.blocked_reference_ready last q Blocked.
 have In2:List.In retained l2.
 { exact(not_ready_retains_member q choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)states next_inputs next_states last_inputs last_states next last l1 e2 retained NotReady Normal2 In1). }
 have Prefix:=MemoryQueueFetchBlocked.MemoryQueueFetchBlocked.blocked_normal_retains_labels q choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)states next_inputs next_states last_inputs last_states next last l1 e2 Blocked Normal2.
 exists t1,m1,e1,l1,t2,m2,e2,l2.
 exact(conj H1(conj H2(conj In1(conj In2 Prefix)))).
Qed.
(* End-to-end receipt adapter: no independent ghost-history premise and no
   live-owner premise. A canceled EX owner still has its retained receipt. *)
Theorem backend_blocked_receipt_survives q choices inputs initial k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output next_inputs next_states
 (next:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states next_inputs next_states)
 last_inputs last_states
 (last:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)next_states last_inputs last_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states next_inputs false=Some next_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]next_states last_inputs false=Some last_states ->
 exists credit e id issue,
 cache=Some credit /\ entry=Some e /\ NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit e /\
 (EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)=q ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state next))=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state last))=true ->
 NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store last)=true ->
 NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store next)=false ->
 exists last_tokens last_stores last_entry last_labels,
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k.+2 last_states last_tokens last_stores last_entry last_labels /\
 List.In(Some e)last_labels).
Proof.
 move=>Initialize Along E Backend Run1 Run2.
 have[credit[e[id[issue[Cache[Entry[Token[Recorded[Origin AcceptedLabel]]]]]]]]]:=backend_accepted_label q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 exists credit,e,id,issue. split;first exact Cache. split;first exact Entry.
 split;first exact Token. split;first exact Recorded. split;first exact Origin.
 move=>Kind Accepted Normal0 Normal1 Normal2 Blocked NotReady.
 have Member:=AcceptedLabel Kind Accepted Normal0.
 have History:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices k states tokens stores entry labels cache query output Pipeline.
 have QueueHistory:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue q choices k states tokens stores entry labels cache CacheHistory.
 have Outcome:=blocked_deadline_report_or_retained q choices k previous edge_inputs states view tokens stores entry labels(Some e)next_inputs next_states next last_inputs last_states last QueueHistory Member Run1 Run2 Normal1 Normal2 Blocked.
 destruct Outcome as[Ready|[nt[nm[ne[nl[lt[lm[le[ll[H1[H2[In1[In2 Prefix]]]]]]]]]]]]].
 - rewrite NotReady in Ready. discriminate Ready.
 - exists lt,lm,le,ll. exact(conj H2 In2).
Qed.
Print Assumptions backend_accepted_label.
Print Assumptions not_ready_retains_member.
Print Assumptions blocked_deadline_report_or_retained.
Print Assumptions backend_blocked_receipt_survives.
End EXMemoryReceiptRetention.
