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
From NutFixed Require CSRPortModeTime CSRPortModeHistory CSRPortModeConditions CSRPortTransaction
 CSRPortGrantedOperand CSRPortAccessOwner CSRPortJointOperand CSRPortSelectedOrigin CSRPortNoForeign
 CSRPortPlainAccess CSRPortSelectors CSRPortOpcode.
From NutFixed Require Import RFPortJointDynamic.
From NutFixed Require CSRPortHistoryCriteria CSRPortStrictPrior.
Module CSRPortStrictEvidence.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortModeTime.CSRPortModeTime LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Group.
Variable selected : Store.t -> Prop.
Variable extra : Store.t -> Store.t -> Prop.
Variable supported : Store.t -> Store.t -> CSRPortOpcode.CSRPortOpcode.form -> Prop.
Definition evidence outgoing choices inputs :=
 windows choices inputs (fun start path _ _ final x y =>
 CSRPortNoForeign.CSRPortNoForeign.fetch_consistent x y /\
 extra x y /\
 (forall f, CSRPortTransaction.CSRPortTransaction.fetched f y -> selected y ->
 (CSRPortPlainAccess.CSRPortPlainAccess.denied y=false ->
  CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y=true ->
  CSRPortSelectedOrigin.CSRPortSelectedOrigin.clear_owner choices start path x f) /\
 (Store.acc 8366%num x<>zeros 7 -> CSRPortPlainAccess.CSRPortPlainAccess.privilege_prior x y /\
  (CSRPortPlainAccess.CSRPortPlainAccess.denied y=false ->
   CSRPortJointOperand.CSRPortJointOperand.needs outgoing choices start path final x f /\
   supported x y f)))).

Definition origin choices inputs result :=
 exists incoming outgoing, RFJoint.proved outgoing /\ RFJointDynamic.realizes incoming outgoing /\
 CSRPortStrictPrior.CSRPortStrictPrior.requests incoming outgoing choices inputs result /\
 windows choices inputs CSRPortModeConditions.CSRPortModeConditions.conditions /\
 CSRPortHistoryCriteria.CSRPortHistoryCriteria.criteria selected extra supported choices inputs.
Lemma derive choices inputs result :
 generated_lo_run choices inputs=Some result -> origin choices inputs result ->
 exists outgoing, RFJoint.proved outgoing /\ evidence outgoing choices inputs.
Proof.
 move=> Run [incoming [outgoing [Valid [Policy [Prior [Modes Raw]]]]]].
 exists outgoing. split; first exact Valid.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have Path:samples inputs=cat (rcons (rcons (rcons xs i0) i1) i2) rest.
 { by rewrite Split -!cats1 -!mathcomp.ssreflect.seq.catA. }
 have Old:=CSRPortStrictPrior.CSRPortStrictPrior.smaller incoming outgoing choices inputs result
   Run Valid Policy Prior _ _ _ Init Path s2.
 exact (CSRPortHistoryCriteria.CSRPortHistoryCriteria.derive selected extra supported outgoing choices inputs result
   Run Modes Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Old).
Qed.
End Group.
Print Assumptions derive.
End CSRPortStrictEvidence.
