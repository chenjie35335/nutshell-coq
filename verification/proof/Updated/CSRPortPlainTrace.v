From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortPlainWalk CSRPortPlainWindow CSRPortPlainInduct CSRPortResetRun CSRPortResetLift
 CSRPortRequestsPlain RFPortJoint CSRPortPairs.
Module CSRPortPlainTrace.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainWalk.CSRPortPlainWalk
 CSRPortPlainWindow.CSRPortPlainWindow CSRPortPlainInduct.CSRPortPlainInduct CSRPortResetRun.CSRPortResetRun
 CSRPortResetLift.CSRPortResetLift.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* Only instruction ownership, access permission and forwarding from earlier
   architectural register events remain as obligations on actual windows. *)
Definition source accept choices inputs :=
 windows choices inputs (fun start path _ _ final x y => obligation accept choices start path final x y).
Definition supported choices inputs := exists accept, RFJoint.proved accept /\ source accept choices inputs.
Lemma all_steps accept choices inputs result :
 generated_lo_run choices inputs = Some result ->
 RFJoint.proved accept -> source accept choices inputs ->
 windows choices inputs target.
Proof.
 move=> Run Valid Source start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Need:=Source _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have [Bound [Sample High]]:=timing _ _ _ _ _ _ Run Split.
 exact (transition (xs:=xs) v w u accept Valid inputs result _ start
    Run Init Trace Bound Sample High EX Mid WB Need).
Qed.
Lemma project_samples issue
 (pr:forall older prev states, requests3 older prev states -> monitored issue older prev states)
 choices xs :
 forall k older prev, Pair.quiet_samples requests3 choices k [::lo_module_0] 0%num xs older prev ->
 Pair.quiet_samples (monitored issue) choices k [::lo_module_0] 0%num xs older prev.
Proof.
 elim:xs=>[|x tail IH] k older prev Req;first exact Logic.I.
 move=> next Eval. have [A B]:=Req next Eval.
 exact (conj (pr _ _ _ A) (IH _ _ _ B)).
Qed.
Theorem project issue
 (pr:forall older prev states, requests3 older prev states -> monitored issue older prev states)
 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 supported choices inputs -> 0 < R.input_count inputs ->
 requests issue choices inputs.
Proof.
 move=> Run [accept [Valid Source]] Pos id ports statements Found trace init Eval.
 have All:=all_steps _ _ _ _ Run Valid Source.
 have Check:=walk _ _ _ Run Pos All.
 have [A B]:=inductive_requests _ _ _ Run Pos Check _ _ _ Found init Eval.
 exact (conj (pr _ _ _ A) (project_samples issue pr choices trace _ _ _ B)).
Qed.
Lemma relaxed choices inputs result :
 generated_lo_run choices inputs = Some result -> supported choices inputs ->
 RequestsRelaxed.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj1 h) choices inputs result). Qed.
Lemma addr choices inputs result :
 generated_lo_run choices inputs = Some result -> supported choices inputs ->
 RequestsAddr.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj1 (proj2 h)) choices inputs result). Qed.
Lemma config choices inputs result :
 generated_lo_run choices inputs = Some result -> supported choices inputs ->
 RequestsConfig.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj2 (proj2 h)) choices inputs result). Qed.
Print Assumptions all_steps.
Print Assumptions project.
Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_49_38_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_67_20_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_69_18_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_70_17_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_76_11_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_76_11_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_75_12_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_75_12_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_74_13_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_74_13_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_73_14_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_73_14_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_72_15_requests choices inputs result Run Assumptions
   (config choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_72_15_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_71_16_requests choices inputs result Run Assumptions
   (config choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_71_16_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_61_26_requests choices inputs result Run Assumptions
   (config choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_61_26_source.
Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_59_28_requests choices inputs result Run Assumptions
   (config choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_59_28_source.
End CSRPortPlainTrace.
