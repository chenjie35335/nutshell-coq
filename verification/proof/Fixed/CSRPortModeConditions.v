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
From NutFixed Require Import CSRPortModeHistory.
From NutFixed Require Import CSRPortModeRecurrence CSRPortTrapPulse CSRPortDelegation EventPortVector
 EventPortReferenceVector EventPortSources.
Module CSRPortModeConditions.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic
 CSRPortModeHistory.CSRPortModeHistory EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition returns x y :=
  active x 78033%num=false /\
  active x 78131%num=(active y 11610%num && ~~ms y && ss y) /\
  active x 78233%num=(active y 11610%num && ms y) /\
  (active x 78131%num=true -> spp (Store.acc 76599%num x)=spp (Store.acc 21061%num y)) /\
  (active x 78233%num=true -> mpp (Store.acc 76599%num x)=mpp (Store.acc 21061%num y)).
Definition conditions (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 active x 76042%num=false ->
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y /\
 (active y 11610%num=true -> active y 19315%num=true ->
  norm (Store.acc 76591%num x)=Store.acc 21023%num y) /\
 (active x 77895%num=false -> returns x y).
Lemma quiet {choices phase states st te} (snap:S.snapshot choices phase states st te) :
 let x:=C.current_values st in
 CSRPortTrapPulse.CSRPortTrapPulse.irq x=false -> Store.acc 77856%num x=[::false].
Proof.
 move=> x Low.
 have [_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (CSRPortTrapPulse.CSRPortTrapPulse.member lo_module_0_stmt_20744 ltac:(right;by left))) Logic.eq_refl.
 change (Store.acc 77856%num x=C.fit (Fuint 1) [::CSRPortTrapPulse.CSRPortTrapPulse.irq x]) in V.
 by rewrite V Low.
Qed.
Theorem walk choices inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs conditions -> windows choices inputs invariant.
Proof.
 move=> Run Ledger.
 apply (CSRPortModeRecurrence.CSRPortModeRecurrence.walk _ _ _ Run).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB R0 Old.
 have [Align [Deleg Ret]]:=Ledger _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB R0.
 have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align.
 split;first exact Pulse. split;last exact Ret.
 move=> Trap. rewrite Trap in Pulse. have /andP [Live Fault]:=Logic.eq_sym Pulse.
 have [_ Capt]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have Armed:active (lane_store v) 75994%num=true by rewrite /active Capt.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have [m [Bits [_ Cause]]]:=proj1 Align Live.
 exact (CSRPortDelegation.CSRPortDelegation.ranked SV SU m (physical (lane_store u))
    Bits (quiet SV (proj1 (proj2 Align Armed))) (actual_flags SU) Cause Old (Deleg Live Fault)).
Qed.
Print Assumptions walk.
End CSRPortModeConditions.
