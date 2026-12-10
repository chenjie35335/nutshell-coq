From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineWitness EXFunctionExecutionPrefixes DUTMemoryReportWidthOwnerExecution LoExecuteSamplesInversion.
Module EXMemoryRequestPipelineExecution.
Definition credits_reached choices initial whole query output :=
 forall e,query=Some e \/output=Some e ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store e).
Lemma advance_reached choices initial whole k state tokens query output :
 credits_reached choices initial whole query output ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k(LoCircuit.LoCircuit.current_values state) ->
 credits_reached choices initial whole(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k state tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output state query output).
Proof.
 move=> Old Current e[Query|Output].
 - have[Previous|[CaptureGuard[Busy New]]]:=EXMemoryRequestPipelineWitness.EXMemoryRequestPipelineWitness.query_cases _ _ _ _ _ Query.
   + exact(Old e(or_introl Previous)).
   + subst e. exact Current.
 - have[Previous|Previous]:=EXMemoryRequestPipelineWitness.EXMemoryRequestPipelineWitness.output_cases _ _ _ _ Output.
   + exact(Old e(or_intror Previous)).
   + exact(Old e(or_introl Previous)).
Qed.
Lemma reached_extend choices initial before after k store :DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial before k store ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(before++after)k store.
Proof.
 move=> [prefix[future[states[state[Whole[Length[Run[Root Values]]]]]]]].
 exists prefix,(future++after),states,state.
 split;first by rewrite Whole catA. split;first exact Length. split;first exact Run. split;assumption.
Qed.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma execute_tail q choices initial whole remaining :forall prefix k older inputs states tokens origins entry labels cache query output final
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 whole=prefix++remaining ->size prefix=k.+1 ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num prefix initial=Some states ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices k states tokens origins entry labels cache query output ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole origins ->credits_reached choices initial whole query output ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::lo_module_0] 0%num remaining states=Some final ->
 exists last tokens origins entry labels cache query output,EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices last final tokens origins entry labels cache query output /\
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole origins /\credits_reached choices initial whole query output /\last.+1=size whole.
Proof.
 induction remaining as[|sample remaining IH];intros prefix k older inputs states tokens origins entry labels cache query output final view Whole Length PrefixRun History Issues Credits Run.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final.
   exists k,tokens,origins,entry,labels,cache,query,output.
   split;first exact History. split;first exact Issues. split;first exact Credits. by rewrite Whole cats0 Length.
 - have[next[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[after _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(prefix++[::sample])initial=Some next.
   { rewrite LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have NewHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history_next q choices k older inputs states sample next tokens origins entry labels cache query output view after History Evaluate.
   have Current:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store view).
   { exists prefix,(sample::remaining),states,(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
     exact(conj Whole(conj Length(conj PrefixRun(conj(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)erefl)))). }
   have NewIssues:=EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.record_reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store view)origins Issues Current.
   have NewCredits:=advance_reached choices initial whole k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query output Credits Current.
   exact(IH(prefix++[::sample])k.+1 states sample next _ _ _ _ _ _ _ final after NewWhole NewLength NewRun NewHistory NewIssues NewCredits Tail).
Qed.
Theorem execute_nonempty q choices reset_sample initial sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]reset_sample true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists tokens origins entry labels cache query output,EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices(size samples)final tokens origins entry labels cache query output /\
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial(sample::samples)origins /\credits_reached choices initial(sample::samples)query output.
Proof.
 move=> Initialize Run.
 have[states[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num[::sample]initial=Some states.
 { cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 have First:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history_first q choices reset_sample initial 0 sample states view Initialize Evaluate.
 have EmptyIssues:EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial(sample::samples)(fun _=>None).
 { move=> id store Impossible. discriminate Impossible. }
 have EmptyCredits:credits_reached choices initial(sample::samples)None None.
 { move=> e[Impossible|Impossible];discriminate Impossible. }
 have[last[tokens[origins[entry[labels[cache[query[output[History[Issues[Credits Last]]]]]]]]]]]:=
 execute_tail q choices initial(sample::samples)samples[::sample]0 initial sample states _ (fun _=>None)None[::]None None None final view erefl erefl FirstRun First EmptyIssues EmptyCredits Tail.
 cbn[seq.size]in Last. inversion Last;subst last.
 exists tokens,origins,entry,labels,cache,query,output. exact(conj History(conj Issues Credits)).
Qed.
Theorem execute_prefix q choices reset_sample initial sample samples future whole final :
 whole=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]reset_sample true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists tokens origins entry labels cache query output,EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices(size samples)final tokens origins entry labels cache query output /\
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole origins /\credits_reached choices initial whole query output.
Proof.
 move=> Whole Initialize Run.
 have[tokens[origins[entry[labels[cache[query[output[History[Issues Credits]]]]]]]]]:=execute_nonempty q choices reset_sample initial sample samples final Initialize Run.
 exists tokens,origins,entry,labels,cache,query,output.
 split;first exact History. split.
 - move=> id store At. rewrite Whole. exact(reached_extend _ _ _ _ _ _(Issues id store At)).
 - move=> e At. rewrite Whole. exact(reached_extend _ _ _ _ _ _(Credits e At)).
Qed.
Print Assumptions execute_prefix.
End EXMemoryRequestPipelineExecution.
