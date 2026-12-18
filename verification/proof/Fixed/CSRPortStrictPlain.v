From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot RFPortJoint RFPortJointGrant RFPortObservation RFPortJointCycle.
From NutFixed Require CSRPortStrictEvidence CSRPortQualifiedTrace CSRPortSelectors.
Module CSRPortStrictPlain.
Definition origin := CSRPortStrictEvidence.CSRPortStrictEvidence.origin CSRPortSelectors.CSRPortSelectors.selected (fun _ _=>True) (fun _ _ _=>True).
Lemma discharge choices inputs result :
 generated_lo_run choices inputs=Some result -> origin choices inputs result ->
 CSRPortQualifiedTrace.CSRPortQualifiedTrace.joint_history choices inputs.
Proof.
 move=> Run Req.
 have [rule [Valid Full]]:=CSRPortStrictEvidence.CSRPortStrictEvidence.derive
   CSRPortSelectors.CSRPortSelectors.selected (fun _ _=>True) (fun _ _ _=>True) _ _ _ Run Req.
 exists rule. split;first exact Valid.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Fetch [_ Chosen]]:=Full _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Fetch.
 move=> f Code Here. have [Clear Input]:=Chosen f Code Here.
 split;first exact Clear. move=> Nz. have [Agree More]:=Input Nz.
 split;first exact Agree. move=> Perm. exact (proj1 (More Perm)).
Qed.
Print Assumptions discharge.
Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_49_38_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_67_20_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_69_18_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_70_17_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_76_11_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_76_11_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_75_12_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_75_12_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_74_13_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_74_13_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_73_14_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_73_14_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_72_15_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_72_15_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_71_16_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_71_16_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_61_26_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_61_26_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortQualifiedTrace.CSRPortQualifiedTrace.lo_assert_backend_wbu_checker_checker_assert_59_28_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_59_28_strict.
End CSRPortStrictPlain.
