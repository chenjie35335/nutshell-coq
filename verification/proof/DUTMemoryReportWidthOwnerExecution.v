From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTMemoryReportWidthOwnerHistory LoExecuteSamplesInversion.
Module DUTMemoryReportWidthOwnerExecution.







Definition reached choices initial samples id source : Prop :=
 exists prefix suffix states state,
 samples=prefix++suffix /\ size prefix=id.+1 /\
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::NutCoreModel.lo_module_0] (0%num) prefix initial=Some states /\
 firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\ source=firrtl.LoCircuit.LoCircuit.current_values state.
Definition sources_reached choices initial samples (entry:NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.owner) :=
 forall id write source,entry=Some(id,(write,source))->reached choices initial samples id source.
Lemma advance_reached choices initial whole k source entry :
 sources_reached choices initial whole entry -> reached choices initial whole k source ->
 sources_reached choices initial whole (NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance k source entry).
Proof.
 move=> Old Current id write store At. unfold NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance in At.
 case Normal:(is_zero(Store.acc (2%num) source)) in At; last discriminate At.
 case Read:(is_zero(Store.acc (1835%num) source)) in At.
 - case Write:(is_zero(Store.acc (1852%num) source)) in At.
   + exact (Old _ _ _ At).
   + inversion At; subst id write store. exact Current.
 - inversion At; subst id write store. exact Current.
Qed.
Lemma execute_tail choices initial whole remaining : forall prefix k previous entry final,
 whole=prefix++remaining -> size prefix=k ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::NutCoreModel.lo_module_0] (0%num) prefix initial=Some previous ->
 NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history choices k previous entry -> sources_reached choices initial whole entry ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) remaining previous=Some final ->
 exists last entry,NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history choices last final entry /\ sources_reached choices initial whole entry.
Proof.
 induction remaining as [|sample remaining IH]; move=> prefix k previous entry final Whole Length PrefixRun History Reached Run.
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run; subst final.
   exists k,entry. exact (conj History Reached).
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have [view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+1 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::NutCoreModel.lo_module_0] (0%num) (prefix++[::sample]) initial=Some next.
   { rewrite firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length.
     cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have NewHistory:=NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history_step choices k previous entry sample next view History Evaluate.
   have NewReached:sources_reached choices initial whole (NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry).
   { apply advance_reached; first exact Reached.
     exists (prefix++[::sample]),remaining,next,(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
     exact (conj NewWhole (conj NewLength (conj NewRun (conj (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) erefl)))). }
   exact (IH (prefix++[::sample]) k.+1 next (NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry) final NewWhole NewLength NewRun NewHistory NewReached Tail).
Qed.
Theorem execute_history choices reset_sample initial samples final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] reset_sample true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::NutCoreModel.lo_module_0] (0%num) samples initial=Some final ->
 exists last entry,NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history choices last final entry /\ sources_reached choices initial samples entry.
Proof.
 move=> Initialize Run.
 apply (execute_tail choices initial samples samples [::] 0 initial None final).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact (NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history_initial choices reset_sample initial Initialize).
 - move=> id write source Impossible. discriminate Impossible.
 - exact Run.
Qed.
Print Assumptions execute_history.
End DUTMemoryReportWidthOwnerExecution.
