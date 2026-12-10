From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExecuteSamplesAppend LoExecuteSamplesInversion DUTLSUStateInitialization DUTLSUConditionalIdleEdge LoRunPrefixSamples.
Module DUTLSUConditionalIdleRun.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoRunPrefixSamples.LoRunPrefixSamples.
Module A:=LoExecuteSamplesAppend.LoExecuteSamplesAppend.
Definition admissible_prefixes choices inputs initial : Prop :=
 forall prefix future states phase previous edge_inputs
 (view:V.edge_view choices phase previous edge_inputs states),
 0 < size prefix -> S.samples inputs=prefix++future ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num prefix initial=Some states ->
 is_zero(Store.acc 41573%num(L.lane_store view))=false ->
 nth false(C.fit(Fuint 7)(Store.acc 7966%num(L.lane_store view)))5=false.
Local Opaque lo_module_0_stmts OX_R.eval_module.
Lemma tail_idle choices inputs initial remaining : forall index prefix future older edge_inputs current final
 (before:V.edge_view choices (OX_F.Cycle index) older edge_inputs current),
 size prefix=index.+1 ->
 S.samples inputs=prefix++(remaining++future) ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (OX_C.zero_sample lo_module_0_ports)(S.samples inputs)) true=Some initial ->
 admissible_prefixes choices inputs initial ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num prefix initial=Some current ->
 Store.acc 44938%num(L.lane_store before)=[::false;false;false] ->
 OX_R.execute_samples choices index.+1 [::lo_module_0] 0%num remaining current=Some final ->
 exists state,C.state_at [::] final=Some state /\ Store.acc 44938%num(C.current_values state)=[::false;false;false].
Proof.
 induction remaining as [|next_sample remaining IH]; intros index prefix future older edge_inputs current final before Length Whole Initialize Legal PrefixRun Idle TailRun.
 - cbn [OX_R.execute_samples] in TailRun. inversion TailRun; subst final.
   exists(V.view_state before). exact(conj (V.view_root before) Idle).
 - have [next [Evaluate Rest]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv choices index.+1 [::lo_module_0] 0%num next_sample remaining current final TailRun.
   have [after _]:=V.successful_edge_view choices (OX_F.Cycle index.+1) current next_sample next Evaluate.
   have ActiveClear:is_zero(Store.acc 41573%num(L.lane_store before))=false ->
    nth false(C.fit(Fuint 7)(Store.acc 7966%num(L.lane_store before)))5=false.
   { apply(Legal prefix ((next_sample::remaining)++future) current (OX_F.Cycle index) older edge_inputs before).
     - by rewrite Length.
     - exact Whole.
     - exact PrefixRun. }
   have NextIdle:=DUTLSUConditionalIdleEdge.DUTLSUConditionalIdleEdge.idle_preserved choices (OX_F.Cycle index) (OX_F.Cycle index.+1) older edge_inputs current next_sample next before after Idle ActiveClear.
   have PrefixNext:OX_R.execute_samples choices 0 [::lo_module_0] 0%num (prefix++[::next_sample]) initial=Some next.
   { rewrite A.execute_append PrefixRun add0n Length.
     cbn [OX_R.execute_samples]. rewrite Evaluate. reflexivity. }
   have LengthNext:size(prefix++[::next_sample])=index.+1.+1.
   { by rewrite seq.size_cat Length /= addn1. }
   have WholeNext:S.samples inputs=(prefix++[::next_sample])++(remaining++future).
   { rewrite -seq.catA. exact Whole. }
   exact(IH index.+1 (prefix++[::next_sample]) future current next_sample next final after LengthNext WholeNext Initialize Legal PrefixNext NextIdle Rest).
Qed.
Theorem execute_idle choices inputs initial first remaining future final :
 S.samples inputs=(first::remaining)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (OX_C.zero_sample lo_module_0_ports)(S.samples inputs)) true=Some initial ->
 admissible_prefixes choices inputs initial ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num (first::remaining) initial=Some final ->
 exists state,C.state_at [::] final=Some state /\ Store.acc 44938%num(C.current_values state)=[::false;false;false].
Proof.
 intros Whole Initialize Legal Run.
 have [current [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv choices 0 [::lo_module_0] 0%num first remaining initial final Run.
 have [view _]:=V.successful_edge_view choices (OX_F.Cycle 0) initial first current Evaluate.
 have Idle:=DUTLSUStateInitialization.DUTLSUStateInitialization.first_edge_idle choices _ initial (OX_F.Cycle 0) first current view Initialize.
 have PrefixRun:OX_R.execute_samples choices 0 [::lo_module_0] 0%num [::first] initial=Some current.
 { cbn [OX_R.execute_samples]. rewrite Evaluate. reflexivity. }
 exact(tail_idle choices inputs initial remaining 0 [::first] future initial first current final view Logic.eq_refl Whole Initialize Legal PrefixRun Idle Tail).
Qed.
Print Assumptions execute_idle.
End DUTLSUConditionalIdleRun.
