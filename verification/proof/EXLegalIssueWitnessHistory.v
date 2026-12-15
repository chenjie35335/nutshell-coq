From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTIssueLegalWitnessRun EXFunctionExecutionPrefixes EXFunctionIssueWitness.
Module EXLegalIssueWitnessHistory.




Local Opaque lo_module_0_stmts OX_R.eval_module.
Theorem reached_issue_legal_source choices inputs initial id store :
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs -> NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) id store ->
 is_zero(Store.acc (8324%num) store)=false ->
 exists frontend_id frontend_store,DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\ Store.acc (46224%num) frontend_store=[::true] /\
 Store.acc (8378%num) store=OX_C.fit (Fuint 64)(Store.acc (47213%num) frontend_store).
Proof.
 move=> Initialize Along [prefix [suffix [states [state [Whole [Length [PrefixRun [Root Same]]]]]]]] Issue.
 destruct prefix as [|sample samples]; first discriminate Length.
 have [current [CurrentRoot CurrentIssue]]:=DUTIssueLegalWitnessRun.DUTIssueLegalWitnessRun.execute_issue_legal_source _ _ _ _ _ _ _ Whole Initialize Along PrefixRun.
 rewrite Root in CurrentRoot. have Equal:=Some_inj CurrentRoot. subst current.
 subst store. exact (CurrentIssue Issue).
Qed.
Theorem execute_legal_sources choices inputs initial sample samples future final :
 NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last tokens stores,NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices last final tokens stores /\
 forall id store,stores id=Some store ->
 exists frontend_id frontend_store,DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\ Store.acc (46224%num) frontend_store=[::true] /\
 Store.acc (8378%num) store=OX_C.fit (Fuint 64)(Store.acc (47213%num) frontend_store).
Proof.
 move=> Samples Initialize Along Run.
 have [last [tokens [stores [History Reached]]]]:=NutProof.EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.execute_nonempty choices _ initial sample samples final Initialize Run.
 have [origins [QueueHistory Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources _ _ _ _ _ History.
 exists last,tokens,stores. split; first exact History.
 move=> id store At.
 have Prefix:=Reached id store At.
 have FullPrefix : NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) id store.
 { destruct Prefix as [prefix [suffix [past_states [past_state [Whole [Length [Execute [Root Same]]]]]]]].
   exists prefix,(suffix++future),past_states,past_state. split.
   - by rewrite Samples Whole catA.
   - exact (conj Length (conj Execute (conj Root Same))). }
 have [older [inputs_now [states [past_origins [view [Past [Same Issue]]]]]]]:=Witness id store At.
 exact (reached_issue_legal_source _ _ _ _ _ Initialize Along FullPrefix Issue).
Qed.
Print Assumptions reached_issue_legal_source.
Print Assumptions execute_legal_sources.
End EXLegalIssueWitnessHistory.
