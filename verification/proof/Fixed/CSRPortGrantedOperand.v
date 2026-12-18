From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CSRPortOpcode
 RFPortJoint RFPortObservation RFPortRun RFPortJointGrant.
From NutFixed Require CSRPortJointOperand.
Module CSRPortGrantedOperand.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition prior incoming choices start samples final x :=
 forall u w past, RFObservation.logged choices start samples final (u::w::x::past) ->
 RFJointGrant.CYC.all_before incoming (w::x::past) /\ RFJointGrant.granted false x past.
Definition required incoming choices start samples final x f :=
 match f with RW | RS | RC=>prior incoming choices start samples final x | _=>True end.
Lemma from_prior incoming outgoing (Valid:RFJoint.proved outgoing)
 (Rule:RFJointGrant.D.realizes incoming outgoing) choices init start samples final x :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 prior incoming choices start samples final x ->
 CSRPortJointOperand.CSRPortJointOperand.needed outgoing choices start samples final x.
Proof.
 move=> Init P u w past Log. have [Earlier Grant]:=P _ _ _ Log.
 exact (RFJointGrant.prior incoming outgoing Valid Rule _ _ _ _ _ _ _ _ _ Init Log Earlier Grant).
Qed.
Lemma granted incoming outgoing (Valid:RFJoint.proved outgoing)
 (Rule:RFJointGrant.D.realizes incoming outgoing) choices init start samples final x f :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 required incoming choices start samples final x f ->
 CSRPortJointOperand.CSRPortJointOperand.needs outgoing choices start samples final x f.
Proof.
 move=> Init. destruct f;try exact (fun _=>Logic.I).
 all: exact (from_prior incoming outgoing Valid Rule _ _ _ _ _ _ Init).
Qed.
Print Assumptions granted.
End CSRPortGrantedOperand.
