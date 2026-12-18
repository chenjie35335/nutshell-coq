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
From NutFixed Require CSRPortStrictEvidence CSRPortStateJointTrace CSRPortStatePair CSRPortStateControl CSRPortOldBank.
Module CSRPortStrictState.
Definition origin := CSRPortStrictEvidence.CSRPortStrictEvidence.origin CSRPortStatePair.CSRPortStatePair.selected CSRPortStateControl.CSRPortStateControl.control (fun x y f=>CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortStatePair.CSRPortStatePair.safety x y f).
Lemma discharge choices inputs result :
 generated_lo_run choices inputs=Some result -> origin choices inputs result ->
 CSRPortStateJointTrace.CSRPortStateJointTrace.joint_history choices inputs.
Proof.
 move=> Run Req.
 have [rule [Valid Full]]:=CSRPortStrictEvidence.CSRPortStrictEvidence.derive
   CSRPortStatePair.CSRPortStatePair.selected CSRPortStateControl.CSRPortStateControl.control (fun x y f=>CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortStatePair.CSRPortStatePair.safety x y f) _ _ _ Run Req.
 exists rule. split;first exact Valid.
 exact Full.
Qed.
Print Assumptions discharge.
Theorem lo_assert_backend_wbu_checker_checker_assert_63_24_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_63_24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortStateJointTrace.CSRPortStateJointTrace.lo_assert_backend_wbu_checker_checker_assert_63_24_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_63_24_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_56_31_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_56_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortStateJointTrace.CSRPortStateJointTrace.lo_assert_backend_wbu_checker_checker_assert_56_31_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_56_31_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_64_23_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_64_23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortStateJointTrace.CSRPortStateJointTrace.lo_assert_backend_wbu_checker_checker_assert_64_23_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_64_23_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_48_39_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_48_39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortStateJointTrace.CSRPortStateJointTrace.lo_assert_backend_wbu_checker_checker_assert_48_39_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_48_39_strict.
End CSRPortStrictState.
