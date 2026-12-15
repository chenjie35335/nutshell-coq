From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMCOriginalPC45HeadInfrastructureAssembly IMEventEnableObservation
 OriginalMemoryWidthConditional IMCMemoryStoreDataExecutionEndpoint IMCMemoryStoreAddressExecutionEndpoint
 IMCMemoryLoadAddressExecutionEndpoint IMCMemoryObservationBoundary GPRPhaseOriginalInitial
 LoadSynchronizedReceiptRunSlim OriginalGPRPolicyConditional.
From NutProof Require IMCExceptionPointAssertions.
Module IMCExceptionObservedRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCMemoryObservationBoundary.IMCMemoryObservationBoundary.
Import IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.
Import IMCExceptionPointAssertions.IMCExceptionPointAssertions.
Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module Store.acc TE.vtyp.
Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq (VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head (LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Definition initialized initial :=
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Definition conditions :=
 lo_assumptions_along choices samples /\ forall initial, initialized initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole /\
 IMCWeakJointRFComponent.IMCWeakJointRFComponent.div_admissible choices samples initial /\
 IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.observed_format choices samples initial /\
 IMCExceptionRouting.IMCExceptionRouting.routing choices initial whole.

(* Event classification from an existing pending owner does not use
   the PC route, DIV results, checker format or external memory constraints. *)
Definition event_scope :=
 forall initial, initialized initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.

Lemma scope_of_conditions : conditions -> event_scope.
Proof.
 move=>[_ Each] initial Init.
 have [Legal [Startup _]]:=Each initial Init.
 exact(conj Legal Startup).
Qed.

(* Each representation boundary guards its own original comparison.
   Width checks and all other comparisons are independent of these
   three memory payload conditions. *)
Definition outcomes phase states :=
 lo_assert_backend_wbu_checker_assert_52_45 choices phase states /\
 List.Forall(fun row=>GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert
   (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row) choices phase states)
   GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows /\
 lo_assert_backend_wbu_checker_assert_91_6 choices phase states /\
 lo_assert_backend_wbu_checker_assert_90_7 choices phase states /\
 lo_assert_backend_wbu_checker_assert_87_10 choices phase states /\
 lo_assert_backend_wbu_checker_assert_19_78 choices phase states /\
 (observation_condition choices samples 79 store_payload_event -> lo_assert_backend_wbu_checker_assert_18_79 choices phase states) /\
 (observation_condition choices samples 80 store_address_event -> lo_assert_backend_wbu_checker_assert_17_80 choices phase states) /\
 lo_assert_backend_wbu_checker_assert_16_81 choices phase states /\
 (observation_condition choices samples 82 load_address_event -> lo_assert_backend_wbu_checker_assert_15_82 choices phase states).

Theorem initial_outcomes initial :
 initialized initial -> outcomes LoFormalExpr.LoFormalExpr.Initial initial.
Proof.
 move=>Init.
 split;first exact(IMCOriginalPC45HeadInfrastructureAssembly.IMCOriginalPC45HeadInfrastructureAssembly.initial_assertion choices _ initial Init).
 split;first exact(GPRPhaseOriginalInitial.GPRPhaseOriginalInitial.initial_all_assertions choices _ initial Init).
 split;first exact(IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial IMEventEnableObservation.IMEventEnableObservation.Instruction6 Init).
 split;first exact(IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial IMEventEnableObservation.IMEventEnableObservation.PC7 Init).
 split;first exact(IMEventEnableObservation.IMEventEnableObservation.original_initial choices _ initial IMEventEnableObservation.IMEventEnableObservation.Valid10 Init).
 split;first exact(OriginalMemoryWidthConditional.OriginalMemoryWidthConditional.initial_assert78 choices _ initial Init).
 split;first by move=>_;exact(IMCMemoryStoreDataExecutionEndpoint.IMCMemoryStoreDataExecutionEndpoint.initial_assert79 choices _ initial Init).
 split;first by move=>_;exact(IMCMemoryStoreAddressExecutionEndpoint.IMCMemoryStoreAddressExecutionEndpoint.initial_assert80 choices _ initial Init).
 split;first exact(OriginalMemoryWidthConditional.OriginalMemoryWidthConditional.initial_assert81 choices _ initial Init).
 move=>_. exact(IMCMemoryLoadAddressExecutionEndpoint.IMCMemoryLoadAddressExecutionEndpoint.initial_assert82 choices _ initial Init).
Qed.
Theorem first_outcomes initial input states0
 (view:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial input states0) :
 initialized initial -> is_zero(Store.acc 1297%num(lane_store view))=false ->
 outcomes (LoFormalExpr.LoFormalExpr.Cycle 0) states0.
Proof.
 move=>Init Hot.
 have Cold:is_zero(Store.acc 8902%num(lane_store view))=false
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal view).
 have Zero:=CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero
   choices reset_sample initial _ input states0 view Init.
 have Event:forall k,IMCExceptionEventComparison.IMCExceptionEventComparison.original
   (IMCExceptionEventCases.IMCExceptionEventCases.mapped k) choices (LoFormalExpr.LoFormalExpr.Cycle 0) states0.
 { move=>k. apply(IMCExceptionEventCases.IMCExceptionEventCases.cases view k).
   move=>Clear. by rewrite Cold in Clear. }
 split.
 - apply(IMCOriginalPC45HeadAssertion.IMCOriginalPC45HeadAssertion.asserted_from_value view).
   move=>Enabled. have Obs:=proj1(IMCPC45ObservedFormatBoundary.IMCPC45ObservedFormatBoundary.enable_exact view)Enabled.
   have [Clear _]:=IMCPCHeadOriginal45Observation.IMCPCHeadOriginal45Observation.observed_fields view Obs.
   by rewrite Hot in Clear.
 - split;first exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase view
     ltac:(move=>Clear;rewrite Hot in Clear;discriminate Clear)).
   split;first exact(Event IMCExceptionEventCases.IMCExceptionEventCases.Instruction6).
   split;first exact(Event IMCExceptionEventCases.IMCExceptionEventCases.PC7).
   split;first exact(Event IMCExceptionEventCases.IMCExceptionEventCases.Valid10).
   split.
   + apply(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.write_from_width_equality view). move=>Gate.
     have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Gate.
     have [Checker _]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view (or_introl Valid).
     by rewrite Zero in Checker.
   + split;first by move=>_;exact(IMCMemoryStoreDataExecutionEndpoint.IMCMemoryStoreDataExecutionEndpoint.first_assert79 view _ Init).
     split;first by move=>_;exact(IMCMemoryStoreAddressExecutionEndpoint.IMCMemoryStoreAddressExecutionEndpoint.first_assert80 view _ Init).
     split.
     * apply(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.read_from_width_equality view). move=>Gate.
       have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view Gate.
       have [Checker _]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view (or_intror Valid).
       by rewrite Zero in Checker.
     * move=>_. exact(IMCMemoryLoadAddressExecutionEndpoint.IMCMemoryLoadAddressExecutionEndpoint.first_assert82 view _ Init).
Qed.

Theorem final_point initial current records :
 conditions -> initialized initial ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num whole initial=Some(states choices current) ->
 LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current) ->
 outcomes (LoFormalExpr.LoFormalExpr.Cycle(cycle choices current)) (states choices current) \/
 IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.pending choices samples initial (cycle choices current).
Proof.
 move=>[Along Domains] Init Run Exec Phase.
 have [Legal [Startup [Div [Format Net]]]]:=Domains initial Init.
 destruct Run as [rst input state view Initialized Eval Prefix Trace|before after rs Past Link Eval].
 - left. apply(first_outcomes initial input state view Init).
   have Start:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first
      choices initial whole rst input state view Initialized Eval Prefix Trace.
   exact(IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_cycle0_hot _ _ _ _ _ Startup Start Logic.eq_refl).
 - have [Ready|Miss]:=at_successor choices samples initial Init Along Legal Startup Net Div Format
      before after rs Past (conj Link Eval);last by right.
   left. destruct Ready as [PC [Bank [[Word [Address Valid]] [Write [Data [StoreAddress [Read LoadAddress]]]]]]].
   split;first exact PC. split;first exact Bank. split;first exact Word.
   split;first exact Address. split;first exact Valid. split;first exact Write.
   have Root:=view_root(actual choices after).
   split.
   + move=>Cond. apply Data. move=>Gate.
     apply(Cond initial _ _ Init Exec Root). by rewrite Phase.
   + split.
     * move=>Cond. apply StoreAddress. move=>Gate.
       apply(Cond initial _ _ Init Exec Root). by rewrite Phase.
     * split;first exact Read. move=>Cond. apply LoadAddress. move=>Gate.
       apply(Cond initial _ _ Init Exec Root). by rewrite Phase.
Qed.

(* The second branch is a remaining proof obligation. It is retained
   in the conclusion, with actual states and a finite cycle bound. *)
Theorem generated_alternatives result :
 generated_lo_run choices samples=Some result -> conditions ->
 outcomes (LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result) \/
 exists initial,initialized initial /\
   IMCExceptionRunAlternatives.IMCExceptionRunAlternatives.pending choices samples initial
    (Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples)).
Proof.
 move=>Run Domain.
 have [initial [Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts samples result OriginalX0Assertion.x0_top_lookup Run.
 have Init:initialized initial:=Initialize.
 have Whole:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num whole initial=
   Some(LoCircuit.LoCircuit.final_state result) := Execute.
 have Count:=OriginalGPRPolicyConditional.OriginalGPRPolicyConditional.sample_count samples.
 case Samples: (LoRunPrefixSamples.LoRunPrefixSamples.samples samples) => [|sample tail] in Execute.
 - rewrite ?Samples in Count. left. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Initial
     by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(initial_outcomes initial Init).
 - rewrite ?Samples in Count. have Prefix:LoRunPrefixSamples.LoRunPrefixSamples.samples samples=(sample::tail)++[::]by rewrite Samples cats0.
   have [current [records [Execution [State Cycle]]]]:=LoadSynchronizedReceiptRunSlim.LoadSynchronizedReceiptRunSlim.execute_prefix
     choices samples initial sample tail [::] (LoCircuit.LoCircuit.final_state result) Prefix Init Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase samples=LoFormalExpr.LoFormalExpr.Cycle(cycle choices current).
   { unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Cycle. }
   rewrite -State in Whole.
   have [Ready|Miss]:=final_point initial current records Domain Init Execution Whole Phase.
   + left. by rewrite Phase -State.
   + right. exists initial. split;first exact Init. rewrite -Count. rewrite Cycle in Miss. exact Miss.
Qed.
End Run.
End IMCExceptionObservedRun.
