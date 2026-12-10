From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportJointHistory EXFunctionExecutionPrefixes DUTMemoryReportWidthOwnerExecution LoExecuteSamplesInversion.
Module EXMemoryReportJointExecution.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module P:=EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.
Module E:=DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition captures_reached choices initial whole entry :=
 forall e,entry=Some e -> E.reached choices initial whole(J.capture_cycle e)(J.capture_store e).
Lemma advance_reached choices initial whole k store tokens entry :
 captures_reached choices initial whole entry ->E.reached choices initial whole k store ->
 captures_reached choices initial whole(J.advance k store tokens entry).
Proof.
 intros Old Current e Same. unfold J.advance in Same.
 case Normal:(is_zero(Store.acc 2%num store)) in Same;last discriminate Same.
 case Read:(is_zero(Store.acc 1835%num store)) in Same.
 - case Write:(is_zero(Store.acc 1852%num store)) in Same.
   + exact(Old e Same).
   + inversion Same;subst e. exact Current.
 - inversion Same;subst e. exact Current.
Qed.
Local Opaque lo_module_0_stmts R.eval_module.
Lemma execute_tail choices initial whole remaining : forall prefix k older inputs states tokens origins entry final
 (view:V.edge_view choices(F.Cycle k)older inputs states),
 whole=prefix++remaining ->size prefix=k.+1 ->
 R.execute_samples choices 0 [::lo_module_0] 0%num prefix initial=Some states ->
 J.history choices k states tokens origins entry ->
 P.sources_reached choices initial whole origins ->captures_reached choices initial whole entry ->
 R.execute_samples choices k.+1 [::lo_module_0] 0%num remaining states=Some final ->
 exists last tokens origins entry,J.history choices last final tokens origins entry /\
 P.sources_reached choices initial whole origins /\ captures_reached choices initial whole entry.
Proof.
 induction remaining as [|sample remaining IH];intros prefix k older inputs states tokens origins entry final view Whole Length PrefixRun History Issues Captures Run.
 - cbn[R.execute_samples] in Run. inversion Run;subst final.
   exists k,tokens,origins,entry. exact(conj History(conj Issues Captures)).
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have [after _]:=V.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:R.execute_samples choices 0 [::lo_module_0] 0%num(prefix++[::sample])initial=Some next.
   { rewrite R.execute_samples_append PrefixRun add0n Length. cbn[R.execute_samples]. rewrite Evaluate. reflexivity. }
   have NewHistory:=J.history_next choices k older inputs states sample next tokens origins entry view after History Evaluate.
   have Current:E.reached choices initial whole k(L.lane_store view).
   { exists prefix,(sample::remaining),states,(V.view_state view).
     exact(conj Whole(conj Length(conj PrefixRun(conj(V.view_root view)erefl)))). }
   have NewIssues:=P.record_reached choices initial whole k(L.lane_store view)origins Issues Current.
   have NewCaptures:=advance_reached choices initial whole k(L.lane_store view)tokens entry Captures Current.
   exact(IH(prefix++[::sample])k.+1 states sample next _ _ _ final after NewWhole NewLength NewRun NewHistory NewIssues NewCaptures Tail).
Qed.
Theorem execute_nonempty choices reset_sample initial sample samples final :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial ->
 R.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists last tokens origins entry,J.history choices last final tokens origins entry /\
 P.sources_reached choices initial(sample::samples)origins /\ captures_reached choices initial(sample::samples)entry.
Proof.
 intros Initialize Run.
 have [states [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have [view _]:=V.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun:R.execute_samples choices 0 [::lo_module_0] 0%num[::sample]initial=Some states.
 { cbn[R.execute_samples]. rewrite Evaluate. reflexivity. }
 have First:=J.history_first choices reset_sample initial 0 sample states view Initialize Evaluate.
 have EmptyIssues:P.sources_reached choices initial(sample::samples)(fun _=>None).
 { intros id store Impossible. discriminate Impossible. }
 have EmptyCaptures:captures_reached choices initial(sample::samples)None.
 { intros e Impossible. discriminate Impossible. }
 exact(execute_tail choices initial(sample::samples)samples[::sample]0 initial sample states _ (fun _=>None)None final view erefl erefl FirstRun First EmptyIssues EmptyCaptures Tail).
Qed.
Print Assumptions execute_nonempty.
End EXMemoryReportJointExecution.
