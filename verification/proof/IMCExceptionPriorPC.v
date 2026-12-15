From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMCOriginalPC45HeadAssertion IMCPC45ObservedFormatBoundary.
From NutProof Require IMCExceptionPointAssertions IMCExceptionObservationBoundary.
Module IMCExceptionPriorPC.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionOverallRun.IMCExceptionOverallRun.
Import IMCExceptionPointAssertions.IMCExceptionPointAssertions.
Import IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Definition earlier_events :=
 event_inputs_to (Nat.pred(Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples))) choices samples.
Definition earlier_cycle:=Nat.pred(Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples)).
Definition pc_conditions :=
 lo_assumptions_along choices samples /\ forall initial, initialized choices samples initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole /\
 IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.div_until
   choices samples initial earlier_cycle /\
 IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices samples initial /\
 IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole.
Lemma restrict_pc : conditions choices samples -> pc_conditions.
Proof.
 move=>[Along Facts]. split;first exact Along. move=>initial Init.
 have [Legal [Startup [Div [Format Net]]]]:=Facts initial Init.
 split;first exact Legal. split;first exact Startup. split;last exact(conj Format Net).
 exact(IMCExceptionRFWeakJointRFComponent.IMCExceptionRFWeakJointRFComponent.restrict_div _ _ _ _ Div).
Qed.
Hypothesis Domain:pc_conditions.
Lemma prefix_scope:event_scope choices samples.
Proof.
 have [_ Law]:=Domain. move=>initial Init.
 have [Legal [Startup _]]:=Law initial Init. exact(conj Legal Startup).
Qed.

Lemma prior_from_inputs initial before records :
 initialized choices samples initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 cycle choices before=earlier_cycle ->
 event_inputs_to (cycle choices before) choices samples ->
 prior choices samples initial before.
Proof.
 move=>Init Run Cut Inputs Clear.
 have [Along Law]:=Domain. have [Legal [Startup [Div [Format Net]]]]:=Law initial Init.
 have F:=IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.supplies_component_boundary
   choices samples initial Format.
 have Positive:0<cycle choices before.
 { rewrite /wires (IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word
     choices initial whole before records Startup Run) in Clear.
   move: Clear. by case: (cycle choices before). }
 rewrite -Cut in Div.
 have [[Ongoing _]|Gap]:=bounded_positive choices samples initial Init Along Legal Startup Net F
   before records Div Run Positive;first exact Ongoing.
 exfalso. apply(event_complete_route choices samples (cycle choices before) prefix_scope Inputs).
 exact(refine_route_to choices samples (cycle choices before) initial prefix_scope Init Gap).
Qed.

(* The current checker already has its PC. What this instruction will do
   to the next PC, memory, or cause selector is irrelevant to PC45. *)
Lemma point_pc initial current records :
 initialized choices samples initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Nat.pred(cycle choices current)=earlier_cycle ->
 event_inputs_to (Nat.pred(cycle choices current)) choices samples ->
 lo_assert_backend_wbu_checker_assert_52_45 choices
    (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current))(states choices current).
Proof.
 move=>Init Run Cut Earlier.
 have [_ Law]:=Domain. have [_ [Startup [_ [Format Net]]]]:=Law initial Init.
 destruct Run as [rst input s0 first Initialize Eval P Trace|before after rs Past Link Eval].
 - have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
     choices initial whole rst input s0 first Initialize Eval P Trace.
   have Hot:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Start Logic.eq_refl.
   exact(proj1(first_outcomes choices samples initial input s0 first Init Hot)).
 - rewrite (EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link) in Cut,Earlier.
   have Prior:=prior_from_inputs initial before rs Init Past Cut Earlier.
   apply(IMCOriginalPC45HeadAssertion.IMCOriginalPC45HeadAssertion.asserted_from_value (actual choices after)).
   move=>Enabled.
   exact(proj1(observed_pc choices samples initial Net Format before after rs Past (conj Link Eval) Prior
       (proj1(IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_exact (actual choices after)) Enabled))).
Qed.

Theorem generated_assert45 result :
 generated_lo_run choices samples=Some result -> earlier_events ->
 lo_assert_backend_wbu_checker_assert_52_45 choices
    (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Earlier.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialized choices samples initial:=Initialize.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples:(LoRunPrefixSamples.LoRunPrefixSamples.samples samples)=>[|sample tail] in Execute.
 - rewrite Samples in Count. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(proj1(initial_outcomes choices samples initial Init)).
 - rewrite Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite Phase -State. apply(point_pc initial current records Init Execution).
   + by rewrite /earlier_cycle -Count Cycle.
   + unfold earlier_events in Earlier. rewrite -Count in Earlier. rewrite Cycle. exact Earlier.
Qed.
End Run.
End IMCExceptionPriorPC.
