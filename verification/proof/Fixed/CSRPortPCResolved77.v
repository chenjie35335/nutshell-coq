From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import ResetExecution TLBExecution RFPortRun RFPortObservation RFPortProduct CheckerRoutes CSRPortResetFacts
 CSRPortResetWarm CSRPortPCResolved CSRPortPCResolvedViews.
Module CSRPortPCResolved77.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma base choices initial xs states stores:
 RFObservation.logged choices initial xs states stores ->
 stores=[::] -> xs=[::] /\ states=initial.
Proof. move=> H. by case:H=>[|p prev prior i final st Log Eval Root]. Qed.
Lemma live choices init initial xs states stores st :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs states stores ->
 C.state_at [::] states=Some st ->
 is_zero (Store.acc 8990%num (C.current_values st))=false ->
 exists w past,stores=C.current_values st::w::past.
Proof.
 move=> Init H. have [Idle Start]:=CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init.
 case:H=>[|p prev prior i final s Log Eval Root].
 - move=> Here. by rewrite (Idle _ Here).
 rewrite Root. move=> E. have Eq:=Some_inj E. subst s.
 case Tail:prior=>[|w past].
 - have [Empty Old]:=base _ _ _ _ _ Log Tail.
   subst p prev. have [No _]:=Start _ _ Eval. by rewrite (No _ Root).
 move=> _. by exists w,past.
Qed.
Definition local_order choices inputs result:=
 forall initial u w past,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) (u::w::past) ->
 is_zero (Store.acc 9959%num u)=false ->
 CSRPortPCResolved.CSRPortPCResolved.ordered (w::past).
Lemma here:List.In route_PC_now routes.
Proof. do 71 right;by left. Qed.
Theorem assertion77 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 local_order choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Flow.
 have [st [te Snap]]:=S.observed choices inputs result Run.
 apply (from_sources Snap route_PC_now here).
 move=> Enabled.
 have Commit:=CSRPortResetFacts.CSRPortResetFacts.selected_commit PC_now 10091%num choices (R.observation_phase inputs) st Logic.eq_refl Enabled.
 have Active:is_zero (Store.acc 8990%num (C.current_values st))=false.
 { case D:(is_zero (Store.acc 8990%num (C.current_values st)));last reflexivity.
   by rewrite (CSRPortResetFacts.CSRPortResetFacts.rooted Snap D) in Commit. }
 have [initial [state [Init [Root [_ Hist]]]]]:=RFTrace.generated_bank_history _ _ _ Run.
 have [stores [Log _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have [w [past Tag]]:=live _ _ _ _ _ _ _ Init Log (S.root Snap) Active.
 rewrite Tag in Log.
 exact (proj2 (CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log (Flow _ _ _ _ Init Log Commit))).
Qed.
Print Assumptions assertion77.
End CSRPortPCResolved77.
