From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportQueueWitness EXMemoryReportJointExecution.
Module EXMemoryReportQueueExecution.
Definition labels_reached choices initial whole labels :=
 List.Forall(EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial whole)labels.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma execute_tail q choices initial whole remaining : forall prefix k older inputs states tokens origins entry labels final
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 whole=prefix++remaining ->size prefix=k.+1 ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num prefix initial=Some states ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens origins entry labels ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole origins ->EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial whole entry ->
 labels_reached choices initial whole labels ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::lo_module_0] 0%num remaining states=Some final ->
 exists last tokens origins entry labels,EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices last final tokens origins entry labels /\
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole origins /\ EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial whole entry /\
 labels_reached choices initial whole labels.
Proof.
 induction remaining as [|sample remaining IH];intros prefix k older inputs states tokens origins entry labels final view Whole Length PrefixRun History Issues Captures Labels Run.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run;subst final.
   exists k,tokens,origins,entry,labels. exact(conj History(conj Issues(conj Captures Labels))).
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have [after _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(prefix++[::sample])initial=Some next.
   { rewrite LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have NewHistory:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next q choices k older inputs states sample next tokens origins entry labels view after History Evaluate.
   have Current:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store view).
   { exists prefix,(sample::remaining),states,(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
     exact(conj Whole(conj Length(conj PrefixRun(conj(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)erefl)))). }
   have NewIssues:=EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.record_reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store view)origins Issues Current.
   have NewCaptures:=EXMemoryReportJointExecution.EXMemoryReportJointExecution.advance_reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry Captures Current.
   have NewLabels:labels_reached choices initial whole
    (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)labels).
   { apply EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.advance_forall;first exact Labels. move=> Unused. exact NewCaptures. }
   exact(IH(prefix++[::sample])k.+1 states sample next _ _ _ _ final after NewWhole NewLength NewRun NewHistory NewIssues NewCaptures NewLabels Tail).
Qed.
Theorem execute_nonempty q choices reset_sample initial sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists last tokens origins entry labels,EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices last final tokens origins entry labels /\
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial(sample::samples)origins /\ EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(sample::samples)entry /\
 labels_reached choices initial(sample::samples)labels.
Proof.
 intros Initialize Run.
 have [states [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num[::sample]initial=Some states.
 { cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 have First:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_first q choices reset_sample initial 0 sample states view Initialize Evaluate.
 have EmptyIssues:EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial(sample::samples)(fun _=>None).
 { intros id store Impossible. discriminate Impossible. }
 have EmptyCaptures:EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(sample::samples)None.
 { intros e Impossible. discriminate Impossible. }
 have EmptyLabels:labels_reached choices initial(sample::samples)[::] by constructor.
 exact(execute_tail q choices initial(sample::samples)samples[::sample]0 initial sample states _ (fun _=>None)None [::] final view erefl erefl FirstRun First EmptyIssues EmptyCaptures EmptyLabels Tail).
Qed.
Print Assumptions execute_nonempty.
End EXMemoryReportQueueExecution.
