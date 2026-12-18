From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution TLBRegisters TLBBindings TLBCanonical TLBReadMuxGeneral.
From NutTLBProtocol Require Import ProtocolDRead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane ProtocolDRegs.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

From NutFixed Require Import TLBDIndividualProof TLBDMinimalCapture TLBRegisterWidths.
From NutFixed Require Import TLBDObservedBoundary.
From NutFixed Require Import TLBDAssertionBoundary.
From NutFixed Require Import TLBDExactScope.
Import LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun.
Module TLBDRunScope.
Definition assertion (field:IndividualDEdge.item) choices phase states :=
 match field with
 | IndividualDEdge.Data => lo_assert_dtlb_tlbExec_assert_2_0 choices phase states
 | IndividualDEdge.Address => lo_assert_dtlb_tlbExec_assert_1_1 choices phase states
 | IndividualDEdge.Valid => lo_assert_dtlb_tlbExec_assert_2 choices phase states end.
Definition enabled (field:IndividualDEdge.item) choices phase state :=
 match field with
 | IndividualDEdge.Data => LoFormalVerification.LoFormalVerification.expr_true choices phase [::]
   (F.PropertyEnable 0) lo_module_0_ports lo_module_0_stmts lo_assert_0_enable state
 | IndividualDEdge.Address => LoFormalVerification.LoFormalVerification.expr_true choices phase [::]
   (F.PropertyEnable 1) lo_module_0_ports lo_module_0_stmts lo_assert_1_enable state
 | IndividualDEdge.Valid => LoFormalVerification.LoFormalVerification.expr_true choices phase [::]
   (F.PropertyEnable 2) lo_module_0_ports lo_module_0_stmts lo_assert_2_enable state
 end.
(* Only the sampled predecessor, and only when the original enable is true.
   The condition refers to circuit signals and source FSM/payload, never to
   the assertion predicate or a demanded DUT/reference equality. *)
Definition supported field choices inputs :=
 forall initial prefix sample prior state current current_state,
 initial_run choices inputs initial ->
 samples inputs = rcons prefix sample -> prefix <> [::] ->
 execute choices initial prefix prior -> C.state_at [::] prior = Some state ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] prior sample false = Some current ->
 C.state_at [::] current = Some current_state ->
 enabled field choices (F.Cycle (size prefix)) current_state ->
 IndividualDEdge.response_ok field (C.current_values state).
Lemma local_iff field {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states) :
 assertion field choices p1 states <->
 (enabled field choices p1 (view_state view) -> IndividualDEdge.response_ok field (lane_store source)).
Proof.
 destruct field; [exact (TLBDExactScope.TLBDExactScope.assertion0_iff source view)
 |exact (TLBDExactScope.TLBDExactScope.assertion1_iff source view)
 |exact (TLBDExactScope.TLBDExactScope.assertion2_iff source view)].
Qed.
Lemma check field choices phase states state :
 C.state_at [::] states = Some state -> IndividualDObservation.safe field (C.current_values state) ->
 assertion field choices phase states.
Proof.
 destruct field; [exact (IndividualDAssertions.check0 choices phase states state)
 |exact (IndividualDAssertions.check1 choices phase states state)
 |exact (IndividualDAssertions.check2 choices phase states state)].
Qed.
Lemma initial_safe field choices inputs initial : initial_run choices inputs initial ->
 exists state, C.state_at [::] initial = Some state /\
 IndividualDObservation.safe field (C.current_values state) /\
 IndividualDEdge.recorded field (C.next_registers state).
Proof.
 move=> Initialize.
 have [state [Root [Current Next]]] := RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head (C.zero_sample lo_module_0_ports) (samples inputs))
 initial lo_module_0_ports lo_module_0_stmts (4227%num) 1 (3624%num)
 r4227_decl_prefix r4227_decl_suffix nutcore_top_lookup r4227_decl_split r4227_decl_after r4227_pending_frame Initialize.
 exists state. split; first exact Root.
 split; left; [exact Current|exact Next].
Qed.
Lemma last_nonempty (ss:seq C.sample) : ss <> [::] -> exists xs x, ss = rcons xs x.
Proof. case: ss /lastP => [|xs x] Nonempty; first contradiction. by exists xs,x. Qed.
Lemma phase_last inputs prefix sample : samples inputs = rcons prefix sample ->
 R.observation_phase inputs = F.Cycle (size prefix).
Proof.
 move=> Hist. have Count : size (samples inputs) = R.input_count inputs.
 { unfold samples. by rewrite size_map size_iota. }
 unfold R.observation_phase. rewrite -Count Hist size_rcons. reflexivity.
Qed.
Theorem sufficient field choices inputs result :
 generated_lo_run choices inputs = Some result -> supported field choices inputs ->
 assertion field choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol.
 have [initial [Initial Execute]] := successful_run_exact_samples choices 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup
 (ResetExecution.ResetExecution.generated_run_original _ _ _ Run).
 have [first [First [Start Zero]]] := initial_safe field choices inputs initial Initial.
 change (execute choices initial (samples inputs) (C.final_state result)) in Execute.
 have Parts (ss:seq C.sample) : ss = [::] \/ exists prefix sample, ss = rcons prefix sample.
 { case: ss /lastP => [|xs x]; [by left|right; by exists xs,x]. }
 destruct (Parts (samples inputs)) as [Empty|[prefix [sample Hist]]].
 - rewrite Empty in Execute.
   change (Some initial = Some (C.final_state result)) in Execute.
   rewrite <- (Some_inj Execute). exact (check field _ _ _ first First Start).
 - rewrite (phase_last _ _ _ Hist).
   rewrite Hist in Execute. have [prior [Before Last]] := split_last _ _ _ _ _ Execute.
   have [view _] := successful_edge_view _ _ _ _ _ Last.
   destruct (Parts prefix) as [Nil|[xs [x Eq]]].
   + rewrite Nil in Before. change (Some initial = Some prior) in Before.
     apply (check field _ _ _ (view_state view) (view_root view)).
     apply (IndividualDObservation.current_safe field view first); last exact Zero.
     by rewrite <- (Some_inj Before).
   + have Nonempty : prefix <> [::].
     { rewrite Eq -cats1. destruct xs; discriminate. }
     have BeforePrefix := Before.
     rewrite Eq in Before.
     have [prev [_ Penultimate]] := split_last _ _ _ _ _ Before.
     have [source _] := successful_edge_view _ _ _ _ _ Penultimate.
     apply (proj2 (local_iff field source view)). move=> Enabled.
     exact (Protocol initial prefix sample prior (view_state source) (C.final_state result)
       (view_state view) Initial Hist Nonempty BeforePrefix (view_root source) Last (view_root view) Enabled).
Qed.
Theorem necessary field choices inputs result :
 generated_lo_run choices inputs = Some result ->
 assertion field choices (R.observation_phase inputs) (C.final_state result) ->
 supported field choices inputs.
Proof.
 move=> Run Checked initial prefix sample prior state current current_state
 Initialize Hist Nonempty Before Root Last CurrentRoot Enabled.
 have [actual_initial [Initial Execute]] := successful_run_exact_samples choices 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup
 (ResetExecution.ResetExecution.generated_run_original _ _ _ Run).
 have InitialEq : initial=actual_initial.
 { unfold initial_run in Initialize. exact (Some_inj (Logic.eq_trans (Logic.eq_sym Initialize) Initial)). }
 subst initial.
 change (execute choices actual_initial (samples inputs) (C.final_state result)) in Execute.
 rewrite Hist in Execute. have [actual_prior [ActualBefore ActualLast]] := split_last _ _ _ _ _ Execute.
 have PriorEq : prior=actual_prior.
 { unfold execute in Before, ActualBefore. exact (Some_inj (Logic.eq_trans (Logic.eq_sym Before) ActualBefore)). }
 subst prior.
 have CurrentEq : current=C.final_state result.
 { exact (Some_inj (Logic.eq_trans (Logic.eq_sym Last) ActualLast)). }
 subst current.
 have [xs [x Eq]] := last_nonempty prefix Nonempty.
 rewrite Eq in Before.
 have [prev [_ Penultimate]] := split_last _ _ _ _ _ Before.
 have [source _] := successful_edge_view _ _ _ _ _ Penultimate.
 have [view _] := successful_edge_view _ _ _ _ _ ActualLast.
 have StateEq : state=view_state source.
 { exact (Some_inj (Logic.eq_trans (Logic.eq_sym Root) (view_root source))). }
 have CurrentStateEq : current_state=view_state view.
 { exact (Some_inj (Logic.eq_trans (Logic.eq_sym CurrentRoot) (view_root view))). }
 subst state current_state.
 rewrite (phase_last _ _ _ Hist) in Checked.
 exact ((proj1 (local_iff field source view) Checked) Enabled).
Qed.
Theorem assertion_iff field choices inputs result :
 generated_lo_run choices inputs = Some result ->
 (assertion field choices (R.observation_phase inputs) (C.final_state result) <-> supported field choices inputs).
Proof.
 move=> Run. split; [exact (necessary field choices inputs result Run)|exact (sufficient field choices inputs result Run)].
Qed.
End TLBDRunScope.
Print Assumptions TLBDRunScope.sufficient.
Print Assumptions TLBDRunScope.necessary.
Print Assumptions TLBDRunScope.assertion_iff.
