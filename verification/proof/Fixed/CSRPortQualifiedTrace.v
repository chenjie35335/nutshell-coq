From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortPlainWalk CSRPortQualifiedWindow CSRPortPlainInduct CSRPortResetRun CSRPortResetLift
 CSRPortRequestsPlain RFPortJoint CSRPortPairs.
From NutFixed Require Import CSRPortNoForeign CSRPortQualified CSRPortOperands CSRPortPlainAccess CSRPortPlainDecision CSRPortJointOperand CSRPortSelectors CSRPortTransaction.
From NutFixed Require Import CSRPortSelectedOrigin.
Module CSRPortQualifiedTrace.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainWalk.CSRPortPlainWalk
 CSRPortQualifiedWindow.CSRPortQualifiedWindow CSRPortPlainInduct.CSRPortPlainInduct CSRPortResetRun.CSRPortResetRun
 CSRPortResetLift.CSRPortResetLift.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* Fetch translation consistency is needed only for a committed six-form
   instruction whose DUT operation was not replaced with a fault. *)
Definition source accept choices inputs :=
 windows choices inputs (fun start path _ _ final x y =>
 CSRPortNoForeign.CSRPortNoForeign.fetch_consistent x y /\
 (forall f, CSRPortTransaction.CSRPortTransaction.fetched f y ->
    CSRPortSelectors.CSRPortSelectors.selected y ->
    (CSRPortPlainAccess.CSRPortPlainAccess.denied y = false ->
      CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y = true ->
      CSRPortSelectedOrigin.CSRPortSelectedOrigin.clear_owner choices start path x f) /\
    (Store.acc 8366%num x <> zeros 7 ->
      CSRPortPlainAccess.CSRPortPlainAccess.privilege_prior x y /\
       (CSRPortPlainAccess.CSRPortPlainAccess.denied y = false ->
      CSRPortJointOperand.CSRPortJointOperand.needs accept choices start path final x f)))).
Definition joint_history choices inputs := exists accept, RFJoint.proved accept /\ source accept choices inputs.
Lemma all_steps accept choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved accept -> source accept choices inputs ->
 windows choices inputs target.
Proof.
 move=> Run Along Valid Source start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Translation Active]:=Source _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Inactive:=CSRPortNoForeign.CSRPortNoForeign.inactive v w u inputs result start xs rest Run Along Init Split Trace Mid Translation.
 have [Bound [Sample High]]:=timing _ _ _ _ _ _ Run Split.
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1 = Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 apply (transition (xs:=xs) v w u accept Valid inputs result (head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) start
    Run Init Trace Bound Sample High EX Mid WB Low).
 split;first exact Inactive.
 move=> f Fetch Selected. have [Clear Grant]:=Active f Fetch Selected.
 split;last exact Grant.
 move=> Permit Request.
 exact (CSRPortSelectedOrigin.CSRPortSelectedOrigin.operation v w u f _ start xs Init Trace EX WB Fetch
   (Clear Permit Request)).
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
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs -> 0 < R.input_count inputs ->
 requests issue choices inputs.
Proof.
 move=> Run Along [accept [Valid Source]] Pos id ports statements Found trace init Eval.
 have All:=all_steps _ _ _ _ Run Along Valid Source.
 have Check:=walk _ _ _ Run Pos All.
 have [A B]:=inductive_requests _ _ _ Run Pos Check _ _ _ Found init Eval.
 exact (conj (pr _ _ _ A) (project_samples issue pr choices trace _ _ _ B)).
Qed.
Lemma relaxed choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs -> joint_history choices inputs ->
 RequestsRelaxed.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj1 h) choices inputs result). Qed.
Lemma addr choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs -> joint_history choices inputs ->
 RequestsAddr.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj1 (proj2 h)) choices inputs result). Qed.
Lemma config choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs -> joint_history choices inputs ->
 RequestsConfig.request_protocol choices inputs.
Proof. exact (project _ (fun a b c h=>proj2 (proj2 h)) choices inputs result). Qed.
Print Assumptions all_steps.
Print Assumptions project.
Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_49_38_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_67_20_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_69_18_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsRelaxed.lo_assert_backend_wbu_checker_checker_assert_70_17_requests choices inputs result Run Assumptions
   (relaxed choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_76_11_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_76_11_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_75_12_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_75_12_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_74_13_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_74_13_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsAddr.lo_assert_backend_wbu_checker_checker_assert_73_14_requests choices inputs result Run Assumptions
   (addr choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_73_14_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_72_15_requests choices inputs result Run Assumptions
   (config choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_72_15_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_71_16_requests choices inputs result Run Assumptions
   (config choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_71_16_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_61_26_requests choices inputs result Run Assumptions
   (config choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_61_26_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsConfig.lo_assert_backend_wbu_checker_checker_assert_59_28_requests choices inputs result Run Assumptions
   (config choices inputs result Run Assumptions Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_59_28_joint.
End CSRPortQualifiedTrace.
