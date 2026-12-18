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
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortModeConditions CSRPortReturnBoundary CSRPortReturnSix CSRPortUnitRetire
 CSRPortTrapPulse CSRPortReturnActive CSRPortPlainIdle CSRPortPlainOther CSRPortTransaction CSRPortOpcode
 CSRPortDecode CSRPortLegalBits FixedCSRSelect CSRPortAlternate.
From NutFixed Require Import CSRPortBalance CSRPortPhysical CSRPortStored CSRPortModeRetire
 CSRPortDelegation EventPortVector EventPortReferenceVector EventPortSources.
Module CSRPortModePulse.
Import EventPortSources.EventPortSources.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortModeConditions.CSRPortModeConditions
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortLegalBits.CSRPortLegalBits
 CSRPortReturnActive.CSRPortReturnActive CSRPortReturnBoundary.CSRPortReturnBoundary.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition instruction x y :=
 if machine y then
  ready x=true /\ Store.acc 78898%num x = from_nat 12 770
 else if supervisor y then
  ready x=true /\ Store.acc 78898%num x = from_nat 12 258
 else ready x=true ->
  testR 12 2 (from_nat 2 2) (Store.acc 78898%num x)=false /\
  testR 12 9 (from_nat 9 258) (Store.acc 78898%num x)=false /\
  testR 12 10 (from_nat 10 770) (Store.acc 78898%num x)=false.
Lemma restore x y :
 norm (Store.acc 76599%num x)=Store.acc 21061%num y ->
 instruction x y -> packet x y.
Proof.
 move=> Saved. unfold instruction,packet.
 case:(machine y).
 - move=> [Ready Address]. split;first exact Ready. split;first exact Address.
   by rewrite /mpp -Saved twice.
 case:(supervisor y);last exact (fun H=>H).
 move=> [Ready Address]. split;first exact Ready. split;first exact Address.
 by rewrite /spp -Saved twice.
Qed.
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 active x 76042%num=false ->
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y /\
 (active y 11610%num=true -> active y 19315%num=false ->
  (CSRPortPlainOther.CSRPortPlainOther.unrelated y \/ Store.acc 8366%num x=zeros 7) ->
  instruction x y).
Theorem controls choices inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs source -> windows choices inputs CSRPortBalance.CSRPortBalance.pulse.
Proof.
 move=> Run Ledger start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Clear Old Pair.
 have [Align Ret]:=Ledger _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Clear.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align.
 split;first exact Pulse. split.
 - move=> Trap. rewrite Trap in Pulse. have /andP [Live Fault]:=Logic.eq_sym Pulse.
   have [_ Capt]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
   have Armed:active (lane_store v) 75994%num=true by rewrite /active Capt.
   have D:=CSRPortStored.CSRPortStored.linked v w u CSRPortPhysical.CSRPortPhysical.RMedeleg
      (proj1 (proj2 (proj1 Pair))) Clear WB.
   have Y:=CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMedeleg.
   have [m [Bits [_ Cause]]]:=proj1 Align Live.
   exact (CSRPortDelegation.CSRPortDelegation.ranked SV SU m (physical (lane_store u))
    Bits (CSRPortModeConditions.CSRPortModeConditions.quiet SV (proj1 (proj2 Align Armed)))
    (actual_flags SU) Cause Old (Logic.eq_sym (Logic.eq_trans Y D))).
 move=> Quiet.
 change (CSRPortModeConditions.CSRPortModeConditions.returns (lane_store v) (lane_store u)).
 have D:=CSRPortStored.CSRPortStored.linked v w u CSRPortPhysical.CSRPortPhysical.RMstatus
      (proj1 (proj1 (proj2 Pair))) Clear WB.
 have Y:=CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMstatus.
 have Restore:=restore (lane_store v) (lane_store u) (Logic.eq_sym (Logic.eq_trans Y D)).
 case Live:(active (lane_store u) 11610%num).
 - rewrite Quiet Live andTb in Pulse.
   have Residual H:=Restore (Ret Live (Logic.eq_sym Pulse) H).
   case:(CSRPortPlainIdle.CSRPortPlainIdle.classify (lane_store u))=>[Away|[f Fetch]].
   + exact (enabled SV SU Live (Residual (or_introl Away))).
   case Z:(Store.acc 8366%num (lane_store v) == zeros 7).
   + exact (enabled SV SU Live (Residual (or_intror (eqP Z)))).
   have NZ:Store.acc 8366%num (lane_store v)<>zeros 7 by move=> Eq;rewrite Eq eqxx in Z.
   have Op:=CSRPortReturnSix.CSRPortReturnSix.operation v w u _ _ _ f Init Trace EX WB Fetch NZ.
   have [UU [SS MM]]:=six SV f Op.
   have [M S0]:=CSRPortModeRetire.CSRPortModeRetire.no_returns SU f (proj2 Fetch).
   rewrite /returns M S0 /lane_store UU SS MM.
   rewrite !andbF. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;discriminate]]].
 apply (off _ _ Live). apply (quiet SV).
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1=Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 unfold ready,active. case E:(is_zero (Store.acc 76041%num (C.current_values (view_state v))));first reflexivity.
 have Contr:=CSRPortUnitRetire.CSRPortUnitRetire.forward v w u Clear Mid Low E.
 by rewrite Live in Contr.
Qed.
Print Assumptions controls.
End CSRPortModePulse.
