From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowRun EXMemoryRequestPipelineOwner.
Module EXMemoryPendingFlowOwner.
Definition same_instruction (stores:nat->option Store.t) entry(c:EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop:=exists id issue e,
 stores id=Some issue /\ entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token c=Some id /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c.
Theorem pending_same_instruction q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)c:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 (query=Some c \/ output=Some c) ->same_instruction stores entry c.
Proof.
 move=> Initialize Along History Flow At.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Witness:=EXMemoryRequestPipelineWitness.EXMemoryRequestPipelineWitness.same_origin_witness _ _ _ _ _ _ _ _ _ _ _ Pipeline c At.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.credits_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History c At.
 have[id[issue[Captured[Bound[Recorded[Function FU]]]]]]:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.witnessed_owner q choices inputs initial stores c Initialize Along Witness Reached.
 have[e[Entry[Token[Cycle Source]]]]:exists e,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token c /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c.
 { destruct At as[Query|Output].
   - exact((@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_matches _ _ _ _ _ _ Flow)c Query).
   - exact((@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.output_matches _ _ _ _ _ _ Flow)c Output). }
 exists id,issue,e. split;first exact Recorded. split;first exact Entry. split;first by rewrite Token.
 exact(conj Captured(conj Cycle Source)).
Qed.
Theorem execute_prefix_same_instruction q choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists past last_inputs tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))past last_inputs final,
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)final tokens stores entry labels cache query output /\
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output /\
 forall c,query=Some c \/ output=Some c ->same_instruction stores entry c.
Proof.
 move=> Whole Initialize Along Run.
 have[past[last_inputs[tokens[stores[entry[labels[cache[query[output[view[History Flow]]]]]]]]]]]:=EXMemoryPendingFlowRun.EXMemoryPendingFlowRun.execute_prefix_flow q choices inputs initial sample samples future final Whole Initialize Along Run.
 exists past,last_inputs,tokens,stores,entry,labels,cache,query,output,view.
 split;first exact History. split;first exact Flow.
 move=> c At. exact(pending_same_instruction q choices inputs initial(size samples)final tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle(size samples))past last_inputs view c Initialize Along History Flow At).
Qed.
Print Assumptions pending_same_instruction.
Print Assumptions execute_prefix_same_instruction.
End EXMemoryPendingFlowOwner.
