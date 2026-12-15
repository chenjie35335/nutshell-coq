From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReceiptRetention EXMemoryFIFOReadyOrder EXMemoryBackendQueueCapacity.
Module EXMemoryAcceptedFIFOConsumption.









Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma same_execution_queue q choices initial whole k previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)
 tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k previous inputs states view tokens stores entry labels cache query output ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels.
Proof.
 move=>E.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial whole k previous inputs states view tokens stores entry labels cache query output E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial whole k states tokens stores entry labels cache query output Trace.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices k states tokens stores entry labels cache query output Pipeline.
 exact(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue q choices k states tokens stores entry labels cache Cache).
Qed.
(* Acceptance bounds the actual predecessor queue; reset-clear insertion puts
   this same backend capture at rank zero or one. No caller label matching is
   needed, and the predecessor is recovered as a present capture. *)
Theorem backend_accepted_position q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists credit e id issue,
 cache=Some credit /\ entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit e /\
 (EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)=q ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 (exists oldlabels,size oldlabels<=1 /\
 labels=(if MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))then behead oldlabels else oldlabels)++[::Some e]) /\
 (labels=[::Some e] \/exists predecessor,labels=[::Some predecessor;Some e])).
Proof.
 move=>Initialize Along E Backend.
 have[credit[e[id[issue[Cache[Entry[Token[Recorded[Origin Transition]]]]]]]]]:=EXMemoryBackendQueueCapacity.EXMemoryBackendQueueCapacity.backend_queue_transition q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 exists credit,e,id,issue. split;first exact Cache. split;first exact Entry.
 split;first exact Token. split;first exact Recorded. split;first exact Origin.
 move=>Kind Accepted Normal.
 have[n[old[i0[s0[ptokens[pstores[pentry[oldlabels[pcache[pquery[poutput[before[Offset[Prior[Bound[Acceptance Labels]]]]]]]]]]]]]]]]:=Transition Kind.
 have Room:size oldlabels<2 by rewrite <-Acceptance;exact Accepted.
 have AtMost:size oldlabels<=1 by move:Room;rewrite ltnS.
 rewrite Normal Room in Labels.
 split;first(exists oldlabels;exact(conj AtMost Labels)).
 have History:=same_execution_queue q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have[state[Root[Widths Present]]]:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.actual_labelled_widths q choices k states tokens stores entry labels History.
 have Small:(List.length oldlabels<=1)%coq_nat.
 { move/leP:AtMost=>AtMost. exact AtMost. }
 destruct oldlabels as[|first rest].
 - case:(MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in Labels;left;exact Labels.
 - destruct rest as[|second rest].
   + case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in Labels.
     * left;exact Labels.
     * have FirstPresent:EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.present first.
       { rewrite Labels in Present. inversion Present;assumption. }
       destruct FirstPresent as[predecessor Same]. rewrite Same in Labels.
       right;exists predecessor;exact Labels.
   + cbn in Small. lia.
Qed.
Lemma singleton_ready_width q choices k previous i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 tokens stores entry e:
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k s0 tokens stores entry[::Some e] ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)=true ->MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true ->
 EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.checker_width q(ActualRegisterLane.ActualRegisterLane.lane_store after)=EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.captured_width e /\
 MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true.
Proof.
 move=>History Run Ready Normal.
 have[captured[tail[Labels[Width[Dequeue Next]]]]]:=EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.ready_consumes_actual_old_head q choices k previous i0 s0 i1 s1 before after tokens stores entry[::Some e]History ltac:(discriminate)Run Ready Normal.
 injection Labels as Same Tail. subst captured tail. exact(conj Width Dequeue).
Qed.
(* A finite receipt-to-checker bridge. Ready is a real branch condition,
   not an eventual-ready environment assumption. The backend capture e is
   recovered here; the caller never supplies the final checker equality. *)
Theorem backend_finite_ready_consumption q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output next_inputs next_states
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states next_inputs next_states)
 last_inputs last_states
 (last:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)next_states last_inputs last_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states next_inputs false=Some next_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]next_states last_inputs false=Some last_states ->
 exists credit e id issue,
 cache=Some credit /\ entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ stores id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit e /\
 (EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)=q ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 (labels=[::Some e] /\
 (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store next)=true ->MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state next))=true ->
 EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.checker_width q(ActualRegisterLane.ActualRegisterLane.lane_store next)=EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.captured_width e /\MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state next))=true)) \/
 (exists predecessor,labels=[::Some predecessor;Some e] /\
 (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store next)=true ->MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state next))=true ->
 EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.checker_width q(ActualRegisterLane.ActualRegisterLane.lane_store next)=EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.captured_width predecessor /\
 (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store last)=true ->MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state last))=true ->
 EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.checker_width q(ActualRegisterLane.ActualRegisterLane.lane_store last)=EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.captured_width e /\MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state last))=true)))).
Proof.
 move=>Initialize Along E Backend Run1 Run2.
 have[credit[e[id[issue[Cache[Entry[Token[Recorded[Origin Position]]]]]]]]]:=backend_accepted_position q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 exists credit,e,id,issue. split;first exact Cache. split;first exact Entry.
 split;first exact Token. split;first exact Recorded. split;first exact Origin.
 move=>Kind Accepted Normal.
 have[Old Shape]:=Position Kind Accepted Normal.
 have History:=same_execution_queue q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 destruct Shape as[Singleton|[predecessor Pair]].
 - left;split;first exact Singleton. move=>Ready NextNormal.
   rewrite Singleton in History.
   exact(singleton_ready_width q choices k previous edge_inputs states next_inputs next_states view next tokens stores entry e History Run1 Ready NextNormal).
 - right;exists predecessor;split;first exact Pair. move=>Ready NextNormal.
   rewrite Pair in History.
   have[Width[NoEnqueue[Dequeue NextHistory]]]:=EXMemoryFIFOReadyOrder.EXMemoryFIFOReadyOrder.two_queued_ready_exposes_second q choices k previous edge_inputs states next_inputs next_states view next tokens stores entry predecessor e History Run1 Ready NextNormal.
   split;first exact Width. move=>Ready2 LastNormal.
   exact(singleton_ready_width q choices k.+1 states next_inputs next_states last_inputs last_states next last _ _ _ e NextHistory Run2 Ready2 LastNormal).
Qed.
Print Assumptions backend_accepted_position.
Print Assumptions backend_finite_ready_consumption.
End EXMemoryAcceptedFIFOConsumption.
