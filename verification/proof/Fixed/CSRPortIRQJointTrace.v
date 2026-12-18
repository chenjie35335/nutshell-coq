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
Module CSRPortIRQJointTrace.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainWalk.CSRPortPlainWalk
 CSRPortTransaction.CSRPortTransaction CSRPortPlainAccess.CSRPortPlainAccess
 CSRPortIRQSlot.CSRPortIRQSlot CSRPortIRQPair.CSRPortIRQPair.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition source accept choices inputs :=
 windows choices inputs (fun start path _ _ final x y =>
 CSRPortNoForeign.CSRPortNoForeign.fetch_consistent x y /\
 (forall f, fetched f y -> selected y ->
    (denied y = false -> requests_write f y = true ->
      CSRPortSelectedOrigin.CSRPortSelectedOrigin.clear_owner choices start path x f) /\
    (Store.acc 8366%num x <> zeros 7 ->
      privilege_prior x y /\
       (denied y = false ->
        CSRPortJointOperand.CSRPortJointOperand.needs accept choices start path final x f /\
        CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortIRQSource.CSRPortIRQSource.condition x y f)))).
Definition joint_history choices inputs := exists accept, RFJoint.proved accept /\ source accept choices inputs.
Lemma different n : List.In n addresses ->
 (FixedCSRPrefixWires.FixedCSRPrefixWires.code == from_nat 12 n) = false.
Proof.
 unfold addresses;cbn [List.In].
 move=> [<-|[<-|[<-|[<-|[<-|[<-|Bad]]]]]];last contradiction.
 all: vm_compute;reflexivity.
Qed.
Lemma old_read {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 selected y -> Store.acc 78898%num x=Store.acc 19671%num y ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortReadSources.CSRPortReadSources.gpr f x y ->
 CSRPortOldBank.CSRPortOldBank.prior x y f ->
 reads f x y.
Proof.
 move=> x y [b [n [k Selected]]] Same Mode GPR Old.
 have [Member Hit]:=membership _ _ _ _ Selected.
 have Addr:=selected_address y n (proj2 (FixedCSRGuards.FixedCSRGuards.address u)) Hit.
 have Good:=proj1 (attributes n Member).
 have Inc:Store.acc 19671%num y \in FixedCSRPresence.FixedCSRPresence.keys.
 { rewrite Addr. exact (proj1 (andP Good)). }
 have Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == Store.acc 19671%num y) = false.
 { rewrite Addr. exact (different _ Member). }
 have D k:=CSRPortOldBank.CSRPortOldBank.read v u k Same Mode Inc Other.
 destruct f.
 - exact GPR.
 - exact (conj GPR (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRS Old)).
 - exact (conj GPR (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRC Old)).
 - exact Logic.I.
 - exact (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI Old).
 - exact (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI Old).
Qed.
Lemma extend choices start xs prev sample states :
 ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
 ProtocolRun.execute choices start (rcons xs sample) states.
Proof.
 rewrite /ProtocolRun.execute -cats1 R.execute_samples_append add0n.
 move=> -> E.
 exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) E).
Qed.
Lemma all_steps accept choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved accept -> source accept choices inputs ->
 windows choices inputs (CSRPortGroupWalk.CSRPortGroupWalk.check RequestsIRQ.issue).
Proof.
 move=> Run Along Valid History start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Translation Active]:=History _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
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
   have Clear:=(proj1 (Active f Fetch Selected)) Permit Request.
   exact ((CSRPortSelectedOrigin.CSRPortSelectedOrigin.operation v w u f _ start xs Init Trace EX WB Fetch Clear) (eqP Z)).
 have NZ:Store.acc 8366%num x <> zeros 7 by move=> Eq;rewrite Eq eqxx in Z.
 pose init:=head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
 have [Frame [Aligned Continue]]:=CSRPortFormEvidence.CSRPortFormEvidence.dispatch
    v w u inputs result init start xs f Run Init Trace Bound Sample EX Mid WB Fetch NZ.
 case:(CSRPortIRQQuiet.CSRPortIRQQuiet.decide y)=>[Selected|Out].
 2: exact (CSRPortIRQQuiet.CSRPortIRQQuiet.away x y f Fetch Aligned (proj2 (CSRPortIssueEnable.CSRPortIssueEnable.strobes SV)) Out).
 have [Priv Data]:=(proj2 (Active f Fetch Selected)) NZ.
 case Bad:(denied y).
 - have [_ [_ [_ [_ [Width _]]]]]:=Frame.
   exact (CSRPortIRQQuiet.CSRPortIRQQuiet.denied_step SV SU f
       (CSRPortOwnedOperation.CSRPortOwnedOperation.operands v EX)
       Fetch (proj1 Aligned) Width Priv Bad).
 have [Source [Old Safe]]:=Data Bad.
   have E0:=extend _ _ _ _ _ _ Trace EX.
   have Mode:FixedCSRXLen.FixedCSRXLen.rv64 y.
   { have First:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset s0.
     { move:E0 High. generalize xs. move=> [|first oldtail] E0 High.
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ i0 [::] _ Init High E0).
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first (rcons oldtail i0) _ Init High E0). }
     have [Saved1 _]:=CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ First Mid.
     have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved1 WB) _ (view_root u).
     by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /y /lane_store Hist. }
   have G:=CSRPortJointOperand.CSRPortJointOperand.window accept Valid choices init start xs older
     i0 s0 i1 s1 i2 s2 v w u f Init Trace EX Mid WB Low Fetch NZ Source.
 have Read:=old_read SV SU f Selected (proj1 Aligned) Mode G Old.
 have InitialMode:=CSRPortSatpHistory.CSRPortSatpHistory.current choices init start xs older _ i0 s0 _ Init Trace EX (view_root v).
 exact (CSRPortIRQPair.CSRPortIRQPair.pair SU x f Frame Fetch (Continue Read) Priv Bad
    (CSRPortIRQSource.CSRPortIRQSource.recover x y f InitialMode Safe)).
Qed.
Print Assumptions old_read.
Print Assumptions all_steps.
Lemma ready choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs -> RequestsIRQ.request_protocol choices inputs.
Proof.
 move=> Run Along [accept [ProofAccept Ledger]] Positive.
 exact (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsIRQ.issue ActiveIRQ.silence
     choices inputs result Run Positive (all_steps accept choices inputs result Run Along ProofAccept Ledger)).
Qed.
Print Assumptions ready.
Theorem lo_assert_backend_wbu_checker_checker_assert_68_19_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_68_19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_68_19_requests choices inputs result Run Along (ready _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_68_19_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_43_44_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_43_44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_43_44_requests choices inputs result Run Along (ready _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_43_44_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_65_22_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_65_22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_65_22_requests choices inputs result Run Along (ready _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_65_22_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_66_21_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_66_21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_66_21_requests choices inputs result Run Along (ready _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_66_21_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_53_34_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_53_34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_53_34_requests choices inputs result Run Along (ready _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_53_34_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_52_35_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_52_35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsIRQ.lo_assert_backend_wbu_checker_checker_assert_52_35_requests choices inputs result Run Along (ready _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_52_35_joint.
End CSRPortIRQJointTrace.
