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
From NutFixed Require Import CSRPortPlainWalk CSRPortPlainInduct CSRPortResetRun CSRPortResetLift
 CSRPortRequestsPlain RFPortJoint CSRPortPairs.
From NutFixed Require Import CSRPortNoForeign CSRPortOperands CSRPortPlainAccess CSRPortJointOperand CSRPortSelectors CSRPortTransaction.
From NutFixed Require Import CSRPortSelectedOrigin.
From NutFixed Require Import CSRPortFormEvidence CSRPortPlainIdle CSRPortCandidate CSRPortPlainOther
 CSRPortMisaHistory CSRPortOwnedOperation CSRPortReadSources CSRPortOldBank FixedCSRXLen
 FixedCSRPresence FixedCSRPrefixWires FixedCSRReadPorts CSRPortIRQSlot CSRPortIRQPair
 CSRPortIRQIdle CSRPortIRQQuiet CSRPortPermission CSRPortRequestsState CSRPortGroupWalk
 CSRPortActiveState CSRPortOpcode.
From NutFixed Require Import CSRPortIRQSource CSRPortSatpHistory.
From NutFixed Require CSRPortMisaStep CSRPortIRQPorts FixedCSRGuards.
From NutFixed Require CSRPortHistoryCriteria CSRPortHistoryPairs CSRPortIRQPhysical CSRPortAccessOwner CSRPortHistoryUpdate CSRPortPrefixWalk.
From NutFixed Require CSRPortIRQMachineHistory CSRPortIRQMachineEvidence CSRPortIRQJointTrace.
Module CSRPortDecodedIRQ.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainWalk.CSRPortPlainWalk
 CSRPortTransaction.CSRPortTransaction CSRPortPlainAccess.CSRPortPlainAccess
 CSRPortIRQSlot.CSRPortIRQSlot CSRPortIRQPair.CSRPortIRQPair.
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
 direct selected
  (fun _ _=>True)
  CSRPortIRQSource.CSRPortIRQSource.condition choices inputs.
Definition step choices accept start path s0 s1 s2 x y :=
 CSRPortPrefixWalk.CSRPortPrefixWalk.smaller choices accept start path s2 ->
 CSRPortHistoryUpdate.CSRPortHistoryUpdate.invIRQ (Some s0) s1 ->
 (CSRPortData.CSRPortData.active y 11610%num=true -> privilege_prior x y) ->
 RequestsIRQ.issue (Some x) y.
Lemma gather accept choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved accept -> source choices inputs -> windows choices inputs (step choices accept).
Proof.
 move=> Run Along Valid Pool start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Prior Relation.
 have [Translation [Events Active]]:=Pool _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Inactive:=CSRPortNoForeign.CSRPortNoForeign.inactive v w u inputs result start xs rest Run Along Init Split Trace Mid Translation.
 have [Bound [Sample High]]:=timing _ _ _ _ _ _ Run Split.
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1 = Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 change (RequestsIRQ.issue (Some (lane_store v)) (lane_store u)).
 pose x:=lane_store v. pose y:=lane_store u.
 have SV:=PCPortRegisters.PCPortRegisters.snap v.
 have SU:=PCPortRegisters.PCPortRegisters.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[N|[f Fetch]].
 - exact (CSRPortIRQIdle.CSRPortIRQIdle.deny SV y
      (CSRPortPlainIdle.CSRPortPlainIdle.idle SV (Inactive N)) (CSRPortIRQIdle.CSRPortIRQIdle.unrelated y N)).
 case Z:(Store.acc 8366%num x == zeros 7).
 - have Silent:is_zero (CSRPortCandidate.CSRPortCandidate.candidate x) = true.
   { case Hit:(is_zero (CSRPortCandidate.CSRPortCandidate.candidate x));first reflexivity.
     have [_ [_ [_ NZ]]]:=CSRPortCandidate.CSRPortCandidate.decode SV Hit.
     exact (False_rect _ (NZ (eqP Z))). }
   apply (CSRPortIRQQuiet.CSRPortIRQQuiet.fault SV SU f Fetch
      (CSRPortPlainIdle.CSRPortPlainIdle.idle SV (or_intror Silent))).
   move=> Selected Permit Request.
   exact ((proj1 (Active f Fetch Selected)) Permit Request (eqP Z)).
 have NZ:Store.acc 8366%num x <> zeros 7 by move=> Eq;rewrite Eq eqxx in Z.
 pose init:=head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
 have [Frame [Aligned Continue]]:=CSRPortFormEvidence.CSRPortFormEvidence.dispatch
    v w u inputs result init start xs f Run Init Trace Bound Sample EX Mid WB Fetch NZ.
 case:(CSRPortIRQQuiet.CSRPortIRQQuiet.decide y)=>[Selected|Out].
 2: exact (CSRPortIRQQuiet.CSRPortIRQQuiet.away x y f Fetch Aligned (proj2 (CSRPortIssueEnable.CSRPortIssueEnable.strobes SV)) Out).
 have Priv:=Relation (proj1 Fetch). have Data:=(proj2 (Active f Fetch Selected)) NZ.
 case Bad:(denied y).
 - have [_ [_ [_ [_ [Width _]]]]]:=Frame.
   exact (CSRPortIRQQuiet.CSRPortIRQQuiet.denied_step SV SU f
       (CSRPortOwnedOperation.CSRPortOwnedOperation.operands v EX)
       Fetch (proj1 Aligned) Width Priv Bad).
 have [Eligible Inputs]:=Data Bad.
 have Source:=CSRPortHistoryCriteria.CSRPortHistoryCriteria.inputs _ accept _ _ _ _ _ Short Eligible.
 have Warm:CSRPortData.CSRPortData.active x 76042%num=false.
 { by rewrite /CSRPortData.CSRPortData.active (proj1 (proj2 (proj2 Frame))). }

   have Flags:=CSRPortIRQMachineHistory.CSRPortIRQMachineHistory.actual v w u init start xs Init Trace EX Mid WB.
   have [IE IP]:=CSRPortIRQMachineEvidence.CSRPortIRQMachineEvidence.shaped v w u (proj1 Prior) WB Warm Flags.
   have Limits:CSRPortIRQPhysical.CSRPortIRQPhysical.restriction x y f.
   { split;first by move=> _;destruct f;try exact Logic.I;exact IE.
     split;first by move=> _;destruct f;try exact Logic.I;exact IP.
     split;first by move=> _;destruct f;try exact Logic.I;exact IP.
     exact Inputs. }
   have E0:=CSRPortIRQJointTrace.CSRPortIRQJointTrace.extend _ _ _ _ _ _ Trace EX.

   have First:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset s0.
     { move:E0 High. generalize xs. move=> [|first oldtail] E0 High.
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ i0 [::] _ Init High E0).
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first (rcons oldtail i0) _ Init High E0). }
     have [Saved1 _]:=CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ First Mid.
     have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved1 WB) _ (view_root u).
   have Mode:FixedCSRXLen.FixedCSRXLen.rv64 y by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /y /lane_store Hist.
 have [Old Safe]:=CSRPortIRQPhysical.CSRPortIRQPhysical.derive v w u f Prior WB Warm Aligned Selected Limits Hist.
   have G:=CSRPortJointOperand.CSRPortJointOperand.window accept Valid choices init start xs older
     i0 s0 i1 s1 i2 s2 v w u f Init Trace EX Mid WB Low Fetch NZ Source.
 have Read:=CSRPortIRQJointTrace.CSRPortIRQJointTrace.old_read SV SU f Selected (proj1 Aligned) Mode G Old.
 have InitialMode:=CSRPortSatpHistory.CSRPortSatpHistory.current choices init start xs older _ i0 s0 _ Init Trace EX (view_root v).
 exact (CSRPortIRQPair.CSRPortIRQPair.pair SU x f Frame Fetch (Continue Read) Priv Bad
    (CSRPortIRQSource.CSRPortIRQSource.recover x y f InitialMode Safe)).
Qed.
Print Assumptions gather.
End CSRPortDecodedIRQ.
