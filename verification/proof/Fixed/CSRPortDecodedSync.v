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
From NutFixed Require CSRPortHistoryCriteria CSRPortHistoryPairs CSRPortSyncPhysical CSRPortAccessOwner CSRPortHistoryUpdate CSRPortPrefixWalk.
From NutFixed Require CSRPortGuardClip CSRPortEpcEvidence CSRPortEpcHistory CSRPortGuardPolicy.
Module CSRPortDecodedSync.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainWalk.CSRPortPlainWalk
 CSRPortTransaction.CSRPortTransaction CSRPortPlainAccess.CSRPortPlainAccess
 CSRPortSyncCells.CSRPortSyncCells.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition limits_only x y f :=
 limits x y f 833 76583%num CSRPortGuardPolicy.CSRPortGuardPolicy.EPC 20529%num /\
 limits x y f 773 76595%num CSRPortGuardPolicy.CSRPortGuardPolicy.VEC 19340%num.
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
 CSRPortModeTime.CSRPortModeTime.windows choices inputs CSRPortEpcHistory.CSRPortEpcHistory.required /\
 direct selected
  (fun _ _=>True)
  limits_only choices inputs.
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
Definition step choices accept start path s0 s1 s2 x y :=
 CSRPortPrefixWalk.CSRPortPrefixWalk.smaller choices accept start path s2 ->
 CSRPortHistoryPairs.CSRPortHistoryPairs.invSync (Some s0) s1 ->
 (CSRPortData.CSRPortData.active y 11610%num=true -> privilege_prior x y) ->
 CSRPortSyncControl.CSRPortSyncControl.control x y ->
 CSRPortHistoryPairs.CSRPortHistoryPairs.issueSync (Some x) y.
Lemma gather accept choices inputs result :
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 RFJoint.proved accept -> source choices inputs -> windows choices inputs (step choices accept).
Proof.
 move=> Run Along Valid [Path Pool] start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Short Prior Relation Events.
 have [Translation [_ Active]]:=Pool _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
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
   exact ((proj1 (Active f Fetch Selected)) Permit Request (eqP Z)).
 have NZ:Store.acc 8366%num x <> zeros 7 by move=> Eq;rewrite Eq eqxx in Z.
 pose init:=head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
 have [Frame [Aligned Continue]]:=CSRPortFormEvidence.CSRPortFormEvidence.dispatch
    v w u inputs result init start xs f Run Init Trace Bound Sample EX Mid WB Fetch NZ.
 case:(decide y)=>[Selected|Out].
 2: exact (CSRPortSyncControl.CSRPortSyncControl.remote SV SU f Fetch Aligned Events Out).
 have Priv:=Relation (proj1 Fetch). have Data:=(proj2 (Active f Fetch Selected)) NZ.
 case Bad:(denied y).
 - exact (CSRPortSyncControl.CSRPortSyncControl.refuse SV SU f
       (CSRPortOwnedOperation.CSRPortOwnedOperation.operands v EX)
       Fetch Aligned Frame Priv Bad Events).
 have [Eligible Limits]:=Data Bad.
 have Source:=CSRPortHistoryCriteria.CSRPortHistoryCriteria.inputs _ accept _ _ _ _ _ Short Eligible.
 have Warm:CSRPortData.CSRPortData.active x 76042%num=false.
 { by rewrite /CSRPortData.CSRPortData.active (proj1 (proj2 (proj2 Frame))). }
 have [_ EP]:=CSRPortEpcHistory.CSRPortEpcHistory.walk _ _ Path _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have Even:=CSRPortEpcEvidence.CSRPortEpcEvidence.shaped v w u (proj1 (proj2 Prior)) WB Warm EP.
 have Clean:CSRPortSyncPhysical.CSRPortSyncPhysical.clean x y f 833 76583%num 0.
 { move=> Hit. destruct f;try exact Logic.I;exact Even. }
 have Full:=CSRPortGuardClip.CSRPortGuardClip.recover v w u f init start xs Init Trace EX Mid WB Prior Warm (conj Clean Limits).
 have [Old Safe]:=CSRPortSyncPhysical.CSRPortSyncPhysical.derive v w u f Prior WB Warm Aligned Selected Full.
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
Print Assumptions gather.
End CSRPortDecodedSync.
