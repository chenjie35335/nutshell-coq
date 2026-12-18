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
Module CSRPortLedgerWindow.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition source choices inputs :=
 CSRPortHistoryCriteria.CSRPortHistoryCriteria.criteria CSRPortSelectors.CSRPortSelectors.selected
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
 exact (CSRPortSelectedOrigin.CSRPortSelectedOrigin.operation v w u f _ start xs Init Trace EX WB Fetch
   (CSRPortAccessOwner.CSRPortAccessOwner.grant _ _ _ _ _ (Clear Permit Request))).
Qed.
Theorem live accept choices inputs result start (xs:seq C.sample) i0 i1 rest older s0 s1 stores :
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved accept -> CSRPortLedger.CSRPortLedger.controls choices accept inputs -> source choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=cat xs (i0::i1::rest) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 RFObservation.logged choices start (rcons (rcons xs i0) i1) s1 stores ->
 RFJointCycle.all_before accept stores ->
 CSRPortPlainInduct.CSRPortPlainInduct.live (Some s0) s1.
Proof.
 move=> Run Along Valid Modes Ledger.
 exact (CSRPortPrefixWalk.CSRPortPrefixWalk.live_prefix choices accept inputs result start xs i0 i1 rest older s0 s1 stores
   Run (all_steps _ _ _ _ Run Along Valid Modes Ledger)).
Qed.
Print Assumptions all_steps.
Print Assumptions live.
End CSRPortLedgerWindow.
