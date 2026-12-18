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
From NutFixed Require CSRPortStrictEvidence CSRPortSyncJointTrace CSRPortSyncCells CSRPortSyncControl CSRPortOldBank.
Module CSRPortStrictSync.
Definition origin := CSRPortStrictEvidence.CSRPortStrictEvidence.origin CSRPortSyncCells.CSRPortSyncCells.selected CSRPortSyncControl.CSRPortSyncControl.control (fun x y f=>CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortSyncCells.CSRPortSyncCells.prior x y f).
Lemma discharge choices inputs result :
 generated_lo_run choices inputs=Some result -> origin choices inputs result ->
 CSRPortSyncJointTrace.CSRPortSyncJointTrace.joint_history choices inputs.
Proof.
 move=> Run Req.
 have [rule [Valid Full]]:=CSRPortStrictEvidence.CSRPortStrictEvidence.derive
   CSRPortSyncCells.CSRPortSyncCells.selected CSRPortSyncControl.CSRPortSyncControl.control (fun x y f=>CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortSyncCells.CSRPortSyncCells.prior x y f) _ _ _ Run Req.
 exists rule. split;first exact Valid.
 exact Full.
Qed.
Print Assumptions discharge.
Theorem lo_assert_backend_wbu_checker_checker_assert_62_25_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_62_25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_62_25_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_62_25_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_60_27_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_60_27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_60_27_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_60_27_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_55_32_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_55_32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_55_32_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_55_32_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_51_36_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_51_36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_51_36_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_51_36_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_54_33_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_54_33_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_54_33_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_50_37_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_50_37_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_50_37_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_58_29_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_58_29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_58_29_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_58_29_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_57_30_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortSyncJointTrace.CSRPortSyncJointTrace.lo_assert_backend_wbu_checker_checker_assert_57_30_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_57_30_strict.
End CSRPortStrictSync.
