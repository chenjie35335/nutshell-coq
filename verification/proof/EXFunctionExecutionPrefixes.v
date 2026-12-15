From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane LoExecuteSamplesInversion EXFunctionHistory DUTFrontendPipelineExecution.
Module EXFunctionExecutionPrefixes.





Definition sources_reached choices initial samples (origins:nat->option Store.t) :=
 forall id store,origins id=Some store -> NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial samples id store.
Lemma record_reached choices initial samples k store origins :
 sources_reached choices initial samples origins -> NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial samples k store ->
 sources_reached choices initial samples (NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k store origins).
Proof.
 move=> Old Current id source At. unfold NutProof.EXFunctionHistory.EXFunctionHistory.record_issue in At.
 case Issue:(is_zero(Store.acc (8324%num) store)) in At; first exact (Old _ _ At).
 case Equal:(Nat.eqb id k) in At; last exact (Old _ _ At).
 apply Nat.eqb_eq in Equal. subst id. inversion At; subst source. exact Current.
Qed.
Lemma execute_tail choices initial whole remaining : forall prefix k older inputs states tokens origins final
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) older inputs states),
 whole=prefix++remaining -> size prefix=k.+1 ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) prefix initial=Some states ->
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens origins -> sources_reached choices initial whole origins ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::lo_module_0] (0%num) remaining states=Some final ->
 exists last tokens origins,NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices last final tokens origins /\ sources_reached choices initial whole origins.
Proof.
 induction remaining as [|sample remaining IH]; move=> prefix k older inputs states tokens origins final view Whole Length PrefixRun History Reached Run.
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run; subst final.
   exists k,tokens,origins. exact (conj History Reached).
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have [after _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole : whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength : size (prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun : firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) (prefix++[::sample]) initial=Some next.
   { rewrite firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length.
     cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have NewHistory:=NutProof.EXFunctionHistory.EXFunctionHistory.origin_next choices k older inputs states sample next tokens origins view after History Evaluate.
   have NewReached : sources_reached choices initial whole (NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store view) origins).
   { apply record_reached; first exact Reached.
     exists prefix,(sample::remaining),states,(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
     exact (conj Whole (conj Length (conj PrefixRun (conj (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) erefl)))). }
   exact (IH (prefix++[::sample]) k.+1 states sample next _ _ final after NewWhole NewLength NewRun NewHistory NewReached Tail).
Qed.
Theorem execute_nonempty choices reset_sample initial sample samples final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] reset_sample true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last tokens origins,NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices last final tokens origins /\ sources_reached choices initial (sample::samples) origins.
Proof.
 move=> Initialize Run.
 have [states [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun : firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) [::sample] initial=Some states.
 { cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 have FirstHistory:=NutProof.EXFunctionHistory.EXFunctionHistory.origin_first choices reset_sample initial 0 sample states view Initialize Evaluate.
 have EmptyReached : sources_reached choices initial (sample::samples) (fun _=>None).
 { intros id source At. discriminate At. }
 exact (execute_tail choices initial (sample::samples) samples [::sample] 0 initial sample states _ (fun _=>None) final view erefl erefl FirstRun FirstHistory EmptyReached Tail).
Qed.
Print Assumptions record_reached.
Print Assumptions execute_nonempty.
End EXFunctionExecutionPrefixes.
