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
From NutFixed Require CSRPortStrictEvidence CSRPortIRQJointTrace CSRPortIRQSlot CSRPortOldBank CSRPortIRQSource.
Module CSRPortStrictIRQ.
Definition origin := CSRPortStrictEvidence.CSRPortStrictEvidence.origin CSRPortIRQSlot.CSRPortIRQSlot.selected (fun _ _=>True) (fun x y f=>CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortIRQSource.CSRPortIRQSource.condition x y f).
Lemma discharge choices inputs result :
 generated_lo_run choices inputs=Some result -> origin choices inputs result ->
 CSRPortIRQJointTrace.CSRPortIRQJointTrace.joint_history choices inputs.
Proof.
 move=> Run Req.
 have [rule [Valid Full]]:=CSRPortStrictEvidence.CSRPortStrictEvidence.derive
   CSRPortIRQSlot.CSRPortIRQSlot.selected (fun _ _=>True) (fun x y f=>CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortIRQSource.CSRPortIRQSource.condition x y f) _ _ _ Run Req.
 exists rule. split;first exact Valid.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Fetch [_ Chosen]]:=Full _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Fetch.
 exact Chosen.
Qed.
Print Assumptions discharge.
Theorem lo_assert_backend_wbu_checker_checker_assert_68_19_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_68_19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortIRQJointTrace.CSRPortIRQJointTrace.lo_assert_backend_wbu_checker_checker_assert_68_19_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_68_19_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_43_44_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_43_44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortIRQJointTrace.CSRPortIRQJointTrace.lo_assert_backend_wbu_checker_checker_assert_43_44_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_43_44_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_65_22_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_65_22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortIRQJointTrace.CSRPortIRQJointTrace.lo_assert_backend_wbu_checker_checker_assert_65_22_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_65_22_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_66_21_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_66_21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortIRQJointTrace.CSRPortIRQJointTrace.lo_assert_backend_wbu_checker_checker_assert_66_21_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_66_21_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_53_34_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_53_34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortIRQJointTrace.CSRPortIRQJointTrace.lo_assert_backend_wbu_checker_checker_assert_53_34_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_53_34_strict.
Theorem lo_assert_backend_wbu_checker_checker_assert_52_35_strict : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 origin choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_52_35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Evidence.
 exact (CSRPortIRQJointTrace.CSRPortIRQJointTrace.lo_assert_backend_wbu_checker_checker_assert_52_35_joint choices inputs result Run Along
   (discharge choices inputs result Run Evidence)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_52_35_strict.
End CSRPortStrictIRQ.
