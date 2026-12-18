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
 FixedCSRPresence FixedCSRPrefixWires FixedCSRReadPorts CSRPortGroupWalk CSRPortOpcode
 CSRPortSyncEvents CSRPortSyncControl CSRPortSyncCells CSRPortRequestsTrap CSRPortActiveTrap.
From NutFixed Require CSRPortCompressedBank CSRPortMisaStep CSRPortIRQPorts FixedCSRGuards.
Module CSRPortSyncJointTrace.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainWalk.CSRPortPlainWalk
 CSRPortTransaction.CSRPortTransaction CSRPortPlainAccess.CSRPortPlainAccess
 CSRPortSyncCells.CSRPortSyncCells.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition source accept choices inputs :=
 windows choices inputs (fun start path _ _ final x y =>
 CSRPortNoForeign.CSRPortNoForeign.fetch_consistent x y /\
 CSRPortSyncControl.CSRPortSyncControl.control x y /\
 (forall f, fetched f y -> selected y ->
    (denied y = false -> requests_write f y = true ->
      CSRPortSelectedOrigin.CSRPortSelectedOrigin.clear_owner choices start path x f) /\
    (Store.acc 8366%num x <> zeros 7 ->
      privilege_prior x y /\
       (denied y = false ->
        CSRPortJointOperand.CSRPortJointOperand.needs accept choices start path final x f /\
        CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortSyncCells.CSRPortSyncCells.prior x y f)))).
Definition joint_history choices inputs := exists accept, RFJoint.proved accept /\ source accept choices inputs.
Lemma old_read {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 selected y -> Store.acc 78898%num x=Store.acc 19671%num y ->
 FixedCSRXLen.FixedCSRXLen.rv64 y -> extract 2 2 (Store.acc 20533%num y)=[::true] ->
 CSRPortReadSources.CSRPortReadSources.gpr f x y ->
 CSRPortOldBank.CSRPortOldBank.prior x y f ->
 reads f x y.
Proof.
 move=> x y [n [Member Hit]] Same Mode Compressed GPR Old.
 have Addr:=selected_address y n (proj2 (FixedCSRGuards.FixedCSRGuards.address u)) Hit.
 have Good:=proj1 (supported n Member).
 have Inc:Store.acc 19671%num y \in FixedCSRPresence.FixedCSRPresence.keys.
 { rewrite Addr. exact (proj1 (andP Good)). }
 have D k:=CSRPortCompressedBank.CSRPortCompressedBank.read v u k Same Mode Inc Compressed.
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
 windows choices inputs (CSRPortGroupWalk.CSRPortGroupWalk.check CSRPortSyncEvents.CSRPortSyncEvents.both).
Proof.
 move=> Run Along Valid History start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [Translation [Events Active]]:=History _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Inactive:=CSRPortNoForeign.CSRPortNoForeign.inactive v w u inputs result start xs rest Run Along Init Split Trace Mid Translation.
 have [Bound [Sample High]]:=timing _ _ _ _ _ _ Run Split.
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1 = Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 change (CSRPortSyncEvents.CSRPortSyncEvents.both (Some (lane_store v)) (lane_store u)).
 pose x:=lane_store v. pose y:=lane_store u.
 have SV:=PCPortRegisters.PCPortRegisters.snap v.
 have SU:=PCPortRegisters.PCPortRegisters.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[N|[f Fetch]].
 - exact (CSRPortSyncEvents.CSRPortSyncEvents.on_event SV SU
      (CSRPortPlainIdle.CSRPortPlainIdle.idle SV (Inactive N))
      (CSRPortSyncEvents.CSRPortSyncEvents.unrelated y N) (proj1 Events)).
 case Z:(Store.acc 8366%num x == zeros 7).
 - have Silent:is_zero (CSRPortCandidate.CSRPortCandidate.candidate x) = true.
   { case Hit:(is_zero (CSRPortCandidate.CSRPortCandidate.candidate x));first reflexivity.
     have [_ [_ [_ NZ]]]:=CSRPortCandidate.CSRPortCandidate.decode SV Hit.
     exact (False_rect _ (NZ (eqP Z))). }
   apply (CSRPortSyncControl.CSRPortSyncControl.fault SV SU f Fetch
      (CSRPortPlainIdle.CSRPortPlainIdle.idle SV (or_intror Silent)) Events).
   move=> Selected Permit Request.
   have Clear:=(proj1 (Active f Fetch Selected)) Permit Request.
   exact ((CSRPortSelectedOrigin.CSRPortSelectedOrigin.operation v w u f _ start xs Init Trace EX WB Fetch Clear) (eqP Z)).
 have NZ:Store.acc 8366%num x <> zeros 7 by move=> Eq;rewrite Eq eqxx in Z.
 pose init:=head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
 have [Frame [Aligned Continue]]:=CSRPortFormEvidence.CSRPortFormEvidence.dispatch
    v w u inputs result init start xs f Run Init Trace Bound Sample EX Mid WB Fetch NZ.
 case:(decide y)=>[Selected|Out].
 2: exact (CSRPortSyncControl.CSRPortSyncControl.remote SV SU f Fetch Aligned Events Out).
 have [Priv Data]:=(proj2 (Active f Fetch Selected)) NZ.
 case Bad:(denied y).
 - exact (CSRPortSyncControl.CSRPortSyncControl.refuse SV SU f
       (CSRPortOwnedOperation.CSRPortOwnedOperation.operands v EX)
       Fetch Aligned Frame Priv Bad Events).
 have [Source [Old Safe]]:=Data Bad.
   have E0:=extend _ _ _ _ _ _ Trace EX.
   have Mode:FixedCSRXLen.FixedCSRXLen.rv64 y /\ extract 2 2 (Store.acc 20533%num y)=[::true].
   { have First:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset s0.
     { move:E0 High. generalize xs. move=> [|first oldtail] E0 High.
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ i0 [::] _ Init High E0).
       - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first (rcons oldtail i0) _ Init High E0). }
     have [Saved1 _]:=CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ First Mid.
     have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved1 WB) _ (view_root u).
     rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /y /lane_store Hist. by split. }
   have G:=CSRPortJointOperand.CSRPortJointOperand.window accept Valid choices init start xs older
     i0 s0 i1 s1 i2 s2 v w u f Init Trace EX Mid WB Low Fetch NZ Source.
 have Read:=old_read SV SU f Selected (proj1 Aligned) (proj1 Mode) (proj2 Mode) G Old.
 exact (CSRPortSyncControl.CSRPortSyncControl.access SV SU f Fetch Aligned Events Selected
   Frame Read (Continue Read) Priv Bad Safe).
Qed.
Print Assumptions old_read.
Print Assumptions all_steps.
Lemma ready_Trap choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs -> RequestsTrap.request_protocol choices inputs.
Proof.
 move=> Run Along [accept [Valid Ledger]] Positive.
 apply (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsTrap.issue ActiveTrap.silence choices inputs result Run Positive).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 exact (proj1 (all_steps accept choices inputs result Run Along Valid Ledger start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB)).
Qed.
Print Assumptions ready_Trap.
Theorem lo_assert_backend_wbu_checker_checker_assert_62_25_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_62_25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_62_25_requests choices inputs result Run Along (ready_Trap _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_62_25_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_60_27_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_60_27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_60_27_requests choices inputs result Run Along (ready_Trap _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_60_27_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_55_32_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_55_32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_55_32_requests choices inputs result Run Along (ready_Trap _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_55_32_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_51_36_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_51_36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_51_36_requests choices inputs result Run Along (ready_Trap _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_51_36_joint.
Lemma ready_Guard choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs -> RequestsGuard.request_protocol choices inputs.
Proof.
 move=> Run Along [accept [Valid Ledger]] Positive.
 apply (CSRPortGroupWalk.CSRPortGroupWalk.walk RequestsGuard.issue ActiveGuard.silence choices inputs result Run Positive).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 exact (proj2 (all_steps accept choices inputs result Run Along Valid Ledger start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB)).
Qed.
Print Assumptions ready_Guard.
Theorem lo_assert_backend_wbu_checker_checker_assert_54_33_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_54_33_requests choices inputs result Run Along (ready_Guard _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_54_33_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_50_37_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_50_37_requests choices inputs result Run Along (ready_Guard _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_50_37_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_58_29_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_58_29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_58_29_requests choices inputs result Run Along (ready_Guard _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_58_29_joint.
Theorem lo_assert_backend_wbu_checker_checker_assert_57_30_joint : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 joint_history choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Ledger.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_57_30_requests choices inputs result Run Along (ready_Guard _ _ _ Run Along Ledger)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_57_30_joint.
End CSRPortSyncJointTrace.
