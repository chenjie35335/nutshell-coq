From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointPC CSRPortModeTime FixedCSRXLen.
From NutFixed Require Import RFPortJointSatpVisible RFPortJointMisaVisible RFPortJointMisa
 RFPortJointUniform RFPortJointPlain RFPortJointProjection RFPortJointCSR RFPortJointCSRPrefix
 CSRPortUniform CSRPortIRQFields CSRPortIRQExposure CSRPortIRQPorts CSRPortPhysical
 CSRPortOldBank FixedCSRPresence FixedCSRPrefixWires RFPortStorage.
Module RFJointIRQSpecialRead.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation satp:=CSRPortUniform.CSRPortUniform.USatp.
Local Notation sid:=CSRPortUniform.CSRPortUniform.addr.
Local Notation misa:=CSRPortIRQFields.CSRPortIRQFields.ISA.
Local Notation mid:=CSRPortIRQFields.CSRPortIRQFields.addr.
Local Notation initial:=CSRPortIRQPorts.CSRPortIRQPorts.misa_reset.
Definition translation past older:=
 RFJointSatpLedger.core past=RFJointSatpLedger.spec older.
Definition architecture past:=RFJointMisaLedger.visible past.
Section Window.
Context {choices inputs result start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:initial_run choices inputs start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Lemma satp_link:
 CSRPortData.CSRPortData.read y 11069%num=CSRPortData.CSRPortData.read x 76565%num <->
 translation past (w::x::past).
Proof.
 have [p [s0 [i [u [Earlier [Y [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [j [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [r [s2 [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [_ [_ [_ [old [Root [[A _] _]]]]]]:=RFJointSatpLedger.history _ _ _ _ _ _ Init Tail.
 have [_ [_ [_ [new [State [[_ [_ B]] _]]]]]]:=RFJointSatpLedger.history _ _ _ _ _ _ Init Earlier.
 rewrite X Y /CSRPortData.CSRPortData.read (proj1 (RFJointSatpLedger.carry v EvX old Root))
  (proj2 (proj2 (RFJointSatpLedger.carry u Eval new State))) A B
  -(RFJointSatpLedger.canon _ (RFJointSatpLedger.core_size _))
  -(RFJointSatpLedger.canon _ (RFJointSatpLedger.spec_size _)).
 rewrite -X. split;exact (fun H=>Logic.eq_sym H).
Qed.
Theorem satp_source:
 Store.acc 19671%num y=sid satp -> Store.acc 78898%num x=sid satp ->
 FixedCSRXLen.FixedCSRXLen.rv64 y -> translation past (w::x::past) -> RFJointCSR.sources y x.
Proof.
 move=> Adr Addr Mode Old. split;first exact (Logic.eq_trans Adr (Logic.eq_sym Addr)).
 split;first exact Mode. split;first by rewrite Adr;exact (RFJointUniform.included satp).
 have Anchor:=proj2 satp_link Old.
 rewrite /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm !fit_uint_low in Anchor.
 have [p [s0 [i [u [Earlier [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [j [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [r [s2 [k [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 rewrite Y in Adr. rewrite X Y in Anchor |- *.
 have Ref:=RFJointUniform.reference (RFStorage.snapshot u) satp Adr.
 have Dut:=RFJointUniform.dut (RFStorage.snapshot v) satp.
 unfold lane_store in *. rewrite Ref Adr Dut. exact (RFJointPlain.full _ _ Anchor).
Qed.
Lemma misa_link: CSRPortData.CSRPortData.active x 76042%num=false ->
 (CSRPortData.CSRPortData.read x 76609%num=initial <-> architecture past).
Proof.
 move=> Warm.
 have [p [s0 [i [u [Earlier [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [j [m [Before [_ [W _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [r [s2 [k [v [Tail [X [Z EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have Split:samples inputs=r++k::j::i::rest by rewrite At Y W Z !cat_rcons.
 have Hi:=RFJointMode.startup _ _ _ Run. rewrite Split in Hi.
 have Past:RFJointMode.high r by destruct r;[exact Logic.I|exact Hi].
 have [old [Root A]]:=RFJointMisaLedger.history _ _ _ _ _ _ Init Tail Past.
 have Reset:=proj1 (CSRPortModeTime.CSRPortModeTime.sampled v r (j::i::rest) Run Split EvX).
 rewrite -X Warm in Reset.
 have Value:Store.acc 76609%num (C.next_registers old)=RFJointMisaLedger.replay past.
 { destruct r;first discriminate Reset. exact A. }
 rewrite X /CSRPortData.CSRPortData.read (proj1 (RFJointMisaLedger.carry v EvX old Root))
    Value RFJointMisaLedger.normalized.
 exact (LatestVisibleWrite.latest_reset_iff RFJointMisaLedger.issued CSRPortData.CSRPortData.norm initial past).
Qed.
Theorem misa_source:
 Store.acc 19671%num y=mid misa -> Store.acc 78898%num x=mid misa ->
 FixedCSRXLen.FixedCSRXLen.rv64 y -> CSRPortData.CSRPortData.active x 76042%num=false ->
 architecture past -> RFJointCSR.sources y x.
Proof.
 move=> Adr Addr Mode Warm Old.
 have K:mid misa \in FixedCSRPresence.FixedCSRPresence.keys by vm_compute.
 have O:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == mid misa)=false by vm_compute.
 apply RFJointProjection.source.
 - exact (Logic.eq_trans Adr (Logic.eq_sym Addr)).
 - exact Mode.
 - rewrite Adr. exact (CSRPortOldBank.CSRPortOldBank.member _ _ K).
 - by rewrite /RFJointCSRPrefix.special Adr O.
 have D:=proj2 (misa_link Warm) Old.
 have Ref:=RFJointMisa.retained _ _ _ _ _ _ _ _ _ _ Run Init At Log.
 have [p [s0 [i [u [Earlier [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [j [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [r [s2 [k [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have SV:=RFStorage.snapshot v. have SU:=RFStorage.snapshot u.
 have H:=CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMisa.
 rewrite Y in Ref. rewrite X in D. rewrite Adr X Y.
 have E:CSRPortData.CSRPortData.read (lane_store u) 11521%num=initial:=
   Logic.eq_trans (Logic.eq_sym H) Ref.
 have Eq:CSRPortIRQFields.CSRPortIRQFields.exposed misa (CSRPortData.CSRPortData.read (lane_store v) 76609%num)=
  CSRPortIRQFields.CSRPortIRQFields.project misa (CSRPortData.CSRPortData.read (lane_store u) 11521%num).
 { rewrite D E. exact (CSRPortIRQFields.CSRPortIRQFields.agrees misa _ Logic.eq_refl). }
 exact (Logic.eq_trans (CSRPortIRQExposure.CSRPortIRQExposure.dut SV misa)
    (Logic.eq_trans Eq (Logic.eq_sym (CSRPortIRQFields.CSRPortIRQFields.reference SU misa)))).
Qed.
End Window.
End RFJointIRQSpecialRead.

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
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortResetRun CSRPortResetLift CSRPortRequestsTrap CSRPortRequestsState
 CSRPortActiveTrap CSRPortActiveState CSRPortTrap CSRPortGuard CSRPortIRQ CSRPortValue CSRPortStatus
 CSRPortTrapEdges CSRPortGuardEdges CSRPortIRQTrace CSRPortValueTrace CSRPortStatusTrace CSRPortStatusShape
 CSRPortTrapSources CSRPortGuardSources CSRPortIRQMasks CSRPortValueMasks CSRPortStatusMasks.
From NutFixed Require Import CSRPortHistoryUpdate CSRPortActivity CSRPortModeTime CSRPortPrefixWalk CSRPortGroupClose.
From NutFixed Require Import RFPortObservation RFPortJoint RFPortJointCycle
 CSRPortHistoryPairs CSRPortPhysical CSRPortStored CSRPortGroupPrefix.
Module RFJointOtherPrior.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortHistoryUpdate.CSRPortHistoryUpdate CSRPortModeTime.CSRPortModeTime
 CSRPortHistoryPairs.CSRPortHistoryPairs RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition rules choices rule inputs :=
 windows choices inputs (needSync choices rule) /\
 windows choices inputs (needState choices rule).
Definition other p:=match p with
 | CSRPortPhysical.CSRPortPhysical.RSatp | CSRPortPhysical.CSRPortPhysical.RMisa
 | CSRPortPhysical.CSRPortPhysical.RSie | CSRPortPhysical.CSRPortPhysical.RSip=>false
 | _=>true end.
Theorem live choices rule inputs result (r:CSRPortPhysical.CSRPortPhysical.cell) start (xs:seq C.sample) i0 i1 rest older s0 s1 stores :
 generated_lo_run choices inputs=Some result ->
 rules choices rule inputs -> other r ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i0::i1::rest) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 logged choices start (rcons (rcons xs i0) i1) s1 stores ->
 RFJointCycle.all_before rule stores ->
 CSRPortStored.CSRPortStored.prior r (F.Cycle (size xs).+1) (Some s0) s1.
Proof.
 move=> Run [Sync State] Allowed Init Split Trace EX Mid Log Earlier.
 have LSync:=CSRPortGroupPrefix.CSRPortGroupPrefix.live_prefix issueSync invSync
   idleSync nextSync choices rule inputs result start xs i0 i1 rest older s0 s1 stores Run
   (CSRPortGroupClose.CSRPortGroupClose.lift issueSync invSync choices rule inputs Sync)
    Init Split Trace EX Mid Log Earlier.
 have LState:=CSRPortGroupPrefix.CSRPortGroupPrefix.live_prefix issueState invState
   idleState nextState choices rule inputs result start xs i0 i1 rest older s0 s1 stores Run
   (CSRPortGroupClose.CSRPortGroupClose.lift issueState invState choices rule inputs State)
    Init Split Trace EX Mid Log Earlier.
 destruct r;try discriminate Allowed.
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj1 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj2 LSync)).
 - exact (proj1 (proj1 LState)).
 - exact (proj1 (proj2 LState)).
 - exact (proj1 (proj2 LState)).
Qed.
End RFJointOtherPrior.


Definition irq_special_read_audit :=
 (@RFJointIRQSpecialRead.satp_link,
  @RFJointIRQSpecialRead.satp_source,
  @RFJointIRQSpecialRead.misa_link,
  @RFJointIRQSpecialRead.misa_source,
  @RFJointOtherPrior.live).
Print Assumptions irq_special_read_audit.
