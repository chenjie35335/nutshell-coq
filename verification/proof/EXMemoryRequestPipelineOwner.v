From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineExecution DUTMemoryReachedView DUTLSULegalInputRun DUTLSURequestOwner DUTMemoryLegalRequestOrigin EXTokenHistoryValidity EXFunctionPacketOrigin EXFunctionHistoryRaw EXMemoryReportJointWitness.
Module EXMemoryRequestPipelineOwner.
Lemma pipeline_origin q choices k states tokens stores entry labels cache query output :
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices k states tokens stores entry labels cache query output ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 move=> History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ History.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
 exact(EXMemoryReportJointHistory.EXMemoryReportJointHistory.projects_same_origin _ _ _ _ _ _ Joint).
Qed.
Lemma reached_idle choices inputs initial id source :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 Store.acc 44938%num source=[::false;false;false].
Proof.
 move=> Initialize Along Reached.
 have[sample[rest[suffix[final[phase[previous[input[view[Whole[Run Source]]]]]]]]]]:=DUTMemoryReachedView.DUTMemoryReachedView.reached_actual_view choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source Reached.
 have[state[Root Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial sample rest suffix final Whole Initialize Along Run.
 have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state.
 rewrite Source. exact Idle.
Qed.
Theorem witnessed_owner q choices inputs initial stores e :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->EXMemoryRequestPipelineWitness.EXMemoryRequestPipelineWitness.witnessed q choices stores e ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store e) ->
 exists id issue,EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token e=Some id /\id<EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e /\stores id=Some issue /\
 Store.acc 7966%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store e)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue) /\
 Store.acc 7967%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store e)=from_nat 3 1.
Proof.
 move=> Initialize Along Witness Reached.
 have Idle:=reached_idle _ _ _ _ _ Initialize Along Reached.
 destruct Witness as[older[pinputs[pstates[ptokens[pstores[entry[labels[cache[query[output[view[History[Source[Token[CaptureGuard Maps]]]]]]]]]]]]]]].
 rewrite Source in Idle.
 have Origin:=pipeline_origin _ _ _ _ _ _ _ _ _ _ _ History.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e)pstates ptokens
 (EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Active:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view CaptureGuard.
 have[id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner view ptokens Valid Idle Active.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_ex_bound _ _ _ _ _ _ Origin Slot.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ Origin id Slot.
 have[_ Function]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions _ _ _ _ _ Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)id Slot.
 rewrite At in Function. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Function.
 have FU:=DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.idle_request_fu_one view Idle Active.
 exists id,issue. split;first by rewrite Token.
 split;first exact Bound. split;first by rewrite(Maps id Bound)At.
 split;rewrite Source;assumption.
Qed.
Print Assumptions witnessed_owner.
End EXMemoryRequestPipelineOwner.
