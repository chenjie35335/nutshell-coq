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
Module CSRPortHistoryCriteria.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortOpcode.CSRPortOpcode.
Definition shorter choices rule start path final :=
 forall u prior, RFObservation.logged choices start path final (u::prior) ->
 RFJointCycle.all_before rule prior.
Definition grant choices start path final x :=
 forall u w past, RFObservation.logged choices start path final (u::w::x::past) ->
 RFJointGrant.granted false x past.
Definition eligible choices start path final x f :=
 match f with RW | RS | RC => grant choices start path final x | _ => True end.
Lemma inputs choices rule start path final x f :
 shorter choices rule start path final -> eligible choices start path final x f ->
 CSRPortJointOperand.CSRPortJointOperand.needs rule choices start path final x f.
Proof.
 move=> Past. destruct f; try exact (fun _=>Logic.I).
 all: move=> Armed u w suffix Log;
    exact (conj (Past _ _ Log) (RFJointGrant.issued _ _ _ (Armed u w suffix Log))).
Qed.
Section Group.
Variable selected : Store.t -> Prop.
Variable extra : Store.t -> Store.t -> Prop.
Variable supported : Store.t -> Store.t -> CSRPortOpcode.CSRPortOpcode.form -> Prop.
Definition criteria choices inputs :=
 windows choices inputs (fun start path _ _ final x y =>
 CSRPortNoForeign.CSRPortNoForeign.fetch_consistent x y /\
 extra x y /\
 (forall f, CSRPortTransaction.CSRPortTransaction.fetched f y -> selected y ->
 (CSRPortPlainAccess.CSRPortPlainAccess.denied y=false ->
  CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y=true ->
  CSRPortAccessOwner.CSRPortAccessOwner.origin choices start path x f) /\
 (Store.acc 8366%num x<>zeros 7 -> CSRPortPlainAccess.CSRPortPlainAccess.denied y=false ->
  eligible choices start path final x f /\
  supported x y f))).
Definition evidence outgoing choices inputs :=
 windows choices inputs (fun start path _ _ final x y =>
 shorter choices outgoing start path final ->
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
Theorem derive outgoing choices samples0 result :
 generated_lo_run choices samples0=Some result ->
 windows choices samples0 CSRPortModeConditions.CSRPortModeConditions.conditions ->
 criteria choices samples0 -> evidence outgoing choices samples0.
Proof.
 move=> Run Controls Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have [Fetch [Extra Chosen]]:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have [Relation _]:=CSRPortModeConditions.CSRPortModeConditions.walk _ _ _ Run Controls
     _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 split;first exact Fetch. split;first exact Extra.
 move=> f Code Here. have [Clear Inputs]:=Chosen f Code Here.
 split.
 - move=> Permit Write. exact (CSRPortAccessOwner.CSRPortAccessOwner.grant _ _ _ _ _ (Clear Permit Write)).
 move=> Nonzero. split;first exact (Relation (proj1 Code)).
 move=> Permit. have [Prior Other]:=Inputs Nonzero Permit.
 split;last exact Other.
 exact (inputs _ _ _ _ _ _ _ Short Prior).
Qed.
End Group.
Print Assumptions derive.
End CSRPortHistoryCriteria.
