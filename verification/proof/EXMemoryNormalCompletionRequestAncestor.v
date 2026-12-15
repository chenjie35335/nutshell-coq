From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCompletionLocalSources EXMemoryReportExecutionAncestorPartial
 EXMemoryReportExecutionAncestorFacts EXMemoryBackendReportReceipt EXMemoryReceiptRetention EXMemoryBackendRequestClient.
Module EXMemoryNormalCompletionRequestAncestor.










Definition point_store {choices}(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Definition point_event {choices}q(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p)).
(* State3 is a real previous partial response, not a free-standing completed
   phase. No global noTrap profile or receipt-exists premise is used. *)
Theorem normal_phase_backend_ancestor q choices inputs initial(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p ->
 NutProof.EXMemoryCompletionLocalSources.EXMemoryCompletionLocalSources.completion_phase(point_store p) ->
 exists n response,n<2 /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n response p /\
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response /\
 Store.acc 45243%num(point_store response)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(point_store response))=false.
Proof.
 destruct p as[k older edge_inputs states view tokens stores entry labels cache query output].
 move=>Initialize Along E Phase.
 destruct Phase as[[Mode Backend]|Partial].
 - exists 0,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output).
   split;first reflexivity. split;first apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
   exact(conj E(conj Mode Backend)).
 - have[r[previous[samples[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[PE Rest]]]]]]]]]]]]]:=
 EXMemoryReportExecutionAncestorPartial.EXMemoryReportExecutionAncestorPartial.partial_same_execution_predecessor
 q choices inputs initial k states tokens stores entry labels cache query output older edge_inputs view Initialize Along E Partial.
   destruct Rest as[Offset[Older[Tokens[Stores[Entries[Cache[Query[Output[Labels[Mode[Backend[PartialFlag[Reset Link]]]]]]]]]]]]].
   exists 1,(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of pv ptokens pstores pentry plabels pcache pquery poutput).
   split;first reflexivity. split.
   + eapply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier;first exact Link. apply NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here.
   + exact(conj PE(conj Mode Backend)).
Qed.
(* The internal CPU backend response cannot appear without a real prior cache
   request. This comes from the actual cache-state history, not a bus axiom. *)
Theorem backend_point_request_origin q choices inputs initial(response:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response ->
 is_zero(Store.acc 1068%num(point_store response))=false ->
 exists credit captured id issue,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response=Some credit /\ NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured /\
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some id /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial
 (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit captured /\
 is_zero(Store.acc 3517%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store credit))=false /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle credit<NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response /\
 firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store credit))=[::false;false] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid(NutProof.EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)))(point_store response)=[::true] /\
 Store.acc 41561%num(point_store response)=[::false] /\
 (NutProof.EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)=q ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(point_event q response)=true ->NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(point_event q response)=true ->
 List.In(Some captured)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)).
Proof.
 destruct response as[k previous edge_inputs states view tokens stores entry labels cache query output].
 move=>Initialize Along E Backend.
 have[credit[captured[id[issue[Cache[Entry[Token[At[Origin[Input PFclear]]]]]]]]]]:=
 NutProof.EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.backend_report_same_retained_instruction q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[actual_credit[ActualCache[Witness[Fire Chosen]]]]:=
 EXMemoryBackendRequestClient.EXMemoryBackendRequestClient.backend_has_same_request_client q choices k states tokens stores entry labels cache
 (LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view CacheHistory Backend.
 rewrite Cache in ActualCache. injection ActualCache as Same. subst actual_credit.
 have Age:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_earlier q choices k states tokens stores entry labels cache CacheHistory credit Cache.
 have[accepted_credit[accepted_capture[accepted_id[accepted_issue[AcceptedCache[AcceptedEntry[AcceptedToken[AcceptedAt[AcceptedOrigin Accepted]]]]]]]]]:=
 NutProof.EXMemoryReceiptRetention.EXMemoryReceiptRetention.backend_accepted_label q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 rewrite Entry in AcceptedEntry. injection AcceptedEntry as Same. subst accepted_capture.
 exists credit,captured,id,issue.
 split;first exact Cache. split;first exact Entry. split;first exact Token. split;first exact At.
 split;first exact Origin. split;first exact Fire. split;first exact Age. split;first exact Chosen.
 split;first exact Input. split;first exact PFclear.
 move=>Kind Normal Enqueue. exact(Accepted Kind Enqueue Normal).
Qed.
Theorem normal_phase_has_actual_request_ancestor q choices inputs initial(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p ->
 NutProof.EXMemoryCompletionLocalSources.EXMemoryCompletionLocalSources.completion_phase(point_store p) ->
 exists n response credit captured id issue,n<2 /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n response p /\
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response /\
 is_zero(Store.acc 1068%num(point_store response))=false /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices response=Some credit /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured /\
 NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some id /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices response id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial
 (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit captured /\
 is_zero(Store.acc 3517%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store credit))=false /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle credit<NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response /\
 (NutProof.EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)=q ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(point_event q response)=true ->NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(point_event q response)=true ->
 List.In(Some captured)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices response)).
Proof.
 move=>Initialize Along E Phase.
 have[n[response[Bound[Chain[Actual[Mode Backend]]]]]]:=normal_phase_backend_ancestor q choices inputs initial p Initialize Along E Phase.
 have[credit[captured[id[issue[Cache[Entry[Token[At[Origin[Fire[Age[Chosen[Input[PFclear Accepted]]]]]]]]]]]]]]:=
 backend_point_request_origin q choices inputs initial response Initialize Along Actual Backend.
 exists n,response,credit,captured,id,issue.
 split;first exact Bound. split;first exact Chain. split;first exact Actual. split;first exact Backend.
 split;first exact Cache. split;first exact Entry. split;first exact Token. split;first exact At.
 split;first exact Origin. split;first exact Fire. split;first exact Age. exact Accepted.
Qed.
Print Assumptions normal_phase_backend_ancestor.
Print Assumptions backend_point_request_origin.
Print Assumptions normal_phase_has_actual_request_ancestor.
End EXMemoryNormalCompletionRequestAncestor.
