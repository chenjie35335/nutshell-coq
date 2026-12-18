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

From NutFixed Require Import CSRPortModeTime RFPortJoint RFPortJointCycle RFPortObservation.
From NutFixed Require CSRPortHistoryCriteria CSRPortLedger CSRPortAccessOwner CSRPortNoForeign CSRPortSelectors
 CSRPortSelectedOrigin CSRPortQualifiedWindow CSRPortPrefixWalk CSRPortPrefixBase CSRPortPlainInduct.
From NutFixed Require CSRPortOpcode CSRPortTransaction CSRPortPlainAccess.
Module CSRPortDecodedPlain.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section LocalOffers.
Variable selected : Store.t -> Prop.
Variable extra : Store.t -> Store.t -> Prop.
Variable supported : Store.t -> Store.t -> CSRPortOpcode.CSRPortOpcode.form -> Prop.
Definition direct choices inputs :=
 windows choices inputs (fun start path _ _ final x y =>
 CSRPortNoForeign.CSRPortNoForeign.fetch_consistent x y /\
 extra x y /\
 (forall f, CSRPortTransaction.CSRPortTransaction.fetched f y -> selected y ->
 (CSRPortPlainAccess.CSRPortPlainAccess.denied y=false ->
  CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y=true ->
  Store.acc 8366%num x<>zeros 7) /\
 (Store.acc 8366%num x<>zeros 7 -> CSRPortPlainAccess.CSRPortPlainAccess.denied y=false ->
  CSRPortHistoryCriteria.CSRPortHistoryCriteria.eligible choices start path final x f /\
  supported x y f))).
End LocalOffers.
Definition source choices inputs :=
 direct CSRPortSelectors.CSRPortSelectors.selected
   (fun _ _=>True) (fun _ _ _=>True) choices inputs.
Lemma all_steps accept choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved accept -> CSRPortLedger.CSRPortLedger.controls choices accept inputs -> source choices inputs ->
 windows choices inputs (CSRPortPrefixWalk.CSRPortPrefixWalk.target choices accept).
Proof.
 move=> Run Along Valid Modes Source start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short.
 have [Translation [_ Active]]:=Source _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Mode:=Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Short.
 have Inactive:=CSRPortNoForeign.CSRPortNoForeign.inactive v w u inputs result start xs rest Run Along Init Split Trace Mid Translation.
 have [Bound [Sample High]]:=timing _ _ _ _ _ _ Run Split.
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1 = Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 apply (CSRPortQualifiedWindow.CSRPortQualifiedWindow.transition (xs:=xs) v w u accept Valid inputs result (head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) start
    Run Init Trace Bound Sample High EX Mid WB Low).
 split;first exact Inactive.
 move=> f Fetch Selected. have [Clear Grant]:=Active f Fetch Selected.
 split;last first.
 - move=> Nonzero. have Data:=Grant Nonzero.
   split;first exact (Mode (proj1 Fetch)). move=> Permit.
   exact (CSRPortHistoryCriteria.CSRPortHistoryCriteria.inputs _ accept _ _ _ _ _ Short (proj1 (Data Permit))).
 move=> Permit Request.
 exact (Clear Permit Request).
Qed.
Print Assumptions all_steps.
End CSRPortDecodedPlain.
