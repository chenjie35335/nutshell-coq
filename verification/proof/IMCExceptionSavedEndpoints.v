From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require MTrapCSRAssertionInitial TValCSRAssertionInitial.
From NutProof Require IMCExceptionSavedRun.
Module IMCExceptionSavedEndpoints.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionSavedReset.IMCExceptionSavedReset.
Import IMCExceptionSavedRun.IMCExceptionSavedRun.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Definition five phase st :=
 lo_assert_backend_wbu_checker_assert_89_8 choices phase st /\
 lo_assert_backend_wbu_checker_assert_73_24 choices phase st /\
 lo_assert_backend_wbu_checker_assert_66_31 choices phase st /\
 lo_assert_backend_wbu_checker_assert_65_32 choices phase st /\
 lo_assert_backend_wbu_checker_assert_64_33 choices phase st.
Theorem initial_five initial :
 initialized choices samples initial -> five LoFormalExpr.LoFormalExpr.Initial initial.
Proof.
 move=>Init. split.
 - exact(IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial
    IMEventEnableObservation.IMEventEnableObservation.Cause8 Init).
 - split;first exact(TValCSRAssertionInitial.TValCSRAssertionInitial.original_initial choices _ initial
     DUTTValCSRBindings.DUTTValCSRBindings.STVal Init).
   split;first exact(TValCSRAssertionInitial.TValCSRAssertionInitial.original_initial choices _ initial
     DUTTValCSRBindings.DUTTValCSRBindings.MTVal Init).
   split;first exact(MTrapCSRAssertionInitial.MTrapCSRAssertionInitial.original_initial choices _ initial
     DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause Init).
   exact(MTrapCSRAssertionInitial.MTrapCSRAssertionInitial.original_initial choices _ initial
     DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC Init).
Qed.

Theorem first_five initial input first_state
 (v:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial input first_state) :
 initialized choices samples initial -> is_zero(Store.acc 1297%num(lane_store v))=false ->
 five (LoFormalExpr.LoFormalExpr.Cycle 0) first_state.
Proof.
 move=>Init Reset.
 have Cold:is_zero(Store.acc 8902%num(lane_store v))=false
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal v).
 have M:forall k,MTrapCSRAssertionObservation.MTrapCSRAssertionObservation.original
   k choices (LoFormalExpr.LoFormalExpr.Cycle 0) first_state.
 { move=>k. apply(MTrapCSRAssertionObservation.MTrapCSRAssertionObservation.original_if_reset_clear
    v k (initial_dut v Init (Machine k) true)). by rewrite Cold. }
 have T:forall k,TValCSRAssertionObservation.TValCSRAssertionObservation.original
   k choices (LoFormalExpr.LoFormalExpr.Cycle 0) first_state.
 { move=>k. apply(TValCSRAssertionObservation.TValCSRAssertionObservation.original_if_reset_clear
    v k (initial_dut v Init (Tval k) true)). by rewrite Cold. }
 split.
 - apply(IMCExceptionEventCases.IMCExceptionEventCases.cases v IMCExceptionEventCases.IMCExceptionEventCases.Cause8).
   by rewrite Cold.
 - exact(conj (T DUTTValCSRBindings.DUTTValCSRBindings.STVal)
    (conj (T DUTTValCSRBindings.DUTTValCSRBindings.MTVal)
    (conj (M DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause) (M DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC)))).
Qed.

Definition codes phase st :=
 lo_assert_backend_wbu_checker_assert_89_8 choices phase st /\
 lo_assert_backend_wbu_checker_assert_65_32 choices phase st /\
 lo_assert_backend_wbu_checker_assert_64_33 choices phase st.
Definition measured (full:bool) phase st :=
 if full then five phase st else codes phase st.
Lemma from_five full phase st : five phase st -> measured full phase st.
Proof.
 case:full;first exact(fun A=>A).
 move=>[Cause [_ [_ Pair]]]. exact(conj Cause Pair).
Qed.
Theorem point_scope full initial current records :
 initialized choices samples initial -> conditions choices samples ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 measured full (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current))(states choices current) \/
 blocked choices samples initial full (cycle choices current).
Proof.
 move=>Init Domain History.
 destruct History as [rst input s0 first Initialize Eval Prefix Trace|ex before rs Past L0 E0].
 - left. apply from_five. apply(first_five initial input s0 first Init).
   have [_ Law]:=Domain. have [_ [Startup _]]:=Law initial Init.
   have Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval Prefix Trace.
   exact(IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Run Logic.eq_refl).
 - have Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next _ _ _ _ _ _ Past L0 E0.
   have Positive:0<cycle choices before by destruct L0;reflexivity.
   case:full.
   + exact(positive_assertions choices samples initial Init Domain before _ Run Positive).
   + exact(positive_codes choices samples initial Init Domain before _ Run Positive).
Qed.

Theorem generated_scope full result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 measured full (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result) \/
 exists initial,initialized choices samples initial /\ blocked choices samples initial full
    (Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples)).
Proof.
 move=>Run Domain.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialized choices samples initial:=Initialize.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples: (LoRunPrefixSamples.LoRunPrefixSamples.samples samples) => [|sample tail] in Execute.
 - rewrite ?Samples in Count. left. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(from_five full _ _ (initial_five initial Init)).
 - rewrite ?Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   have [Ready|Miss]:=point_scope full initial current records Init Domain Execution.
   + left. by rewrite Phase -State.
   + right. exists initial. split;first exact Init. rewrite -Count. rewrite Cycle in Miss. exact Miss.
Qed.
Definition generated_five := generated_scope true.
Definition generated_codes := generated_scope false.
End Run.
End IMCExceptionSavedEndpoints.
