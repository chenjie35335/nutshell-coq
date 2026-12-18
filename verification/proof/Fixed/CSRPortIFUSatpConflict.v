From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortIllegal CSRPortLocal CSRPortALU CSRPortGateWords CSRPortAbsentNodes ActualEdgeSnapshot.
From NutFixed Require Import CSRPortIFUSatpChoice CSRPortIFUResolvedFU CSRPortIFUSatpVector CSRPortIFUSatpDenial
 CSRPortIFUSatpIllegal CSRPortPCRedirect CSRPortPCResolved CSRPortPCIBFPorts CSRPortPCIBFForecast.
From NutFixed Require Import CSRPortIFUSatpCase FixedCSRSelect FixedCSRCommon CSRPortIFURefTrap CSRPortPCObserved
 CSRPortModeTime CSRPortTrapHistory CSRPortIFURefLow CSRPortIFUPlusFour.
Module CSRPortIFUSatpConflict.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData.
Definition check (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=
 CSRPortIFUSatpDenial.CSRPortIFUSatpDenial.zero_write x ->
 active y 11610%num=true ->
 FixedCSRSelect.FixedCSRSelect.active y FixedCSRCommon.FixedCSRCommon.RW=true ->
 Store.acc 19164%num y=zeros 2 -> Store.acc 19671%num y=from_nat 12 384 ->
 active x 77895%num=true /\ active y 19315%num=true /\
 (CSRPortPCObserved.CSRPortPCObserved.step x y ->
   low 2 (Store.acc 76034%num x)=zeros 2).
Theorem necessary choices inputs result :
 generated_lo_run choices inputs=Some result ->
 CSRPortModeTime.CSRPortModeTime.windows choices inputs check.
Proof.
 move=> Run start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Zero Live Op Mode Addr.
 have [Pulse [_ Target]]:=CSRPortIFUSatpCase.CSRPortIFUSatpCase.collision v EX Zero.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have Trap:=CSRPortIFURefTrap.CSRPortIFURefTrap.u_satp Snap FixedCSRCommon.FixedCSRCommon.RW Live Op Mode Addr.
 have Dest:=CSRPortTrapHistory.CSRPortTrapHistory.actual choices inputs result Run
    start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Live Trap.
 have Bits:=CSRPortIFURefLow.CSRPortIFURefLow.aligned Snap Dest.
 change (low 2 (C.fit (Fuint 64) (Store.acc 19314%num (lane_store u)))=zeros 2) in Bits.
 refine (conj Pulse (conj Trap _)).
 rewrite /CSRPortPCObserved.CSRPortPCObserved.step Target.
 have Flag:is_zero (Store.acc 19315%num (lane_store u))=false by move:Trap;rewrite /active;case:(is_zero _).
 rewrite Flag. move=> Eq.
 rewrite Eq in Bits.
 exact (Logic.eq_trans (Logic.eq_sym (CSRPortIFUPlusFour.CSRPortIFUPlusFour.advance
    (Store.acc 76034%num (lane_store v)))) Bits).
Qed.
Print Assumptions necessary.
End CSRPortIFUSatpConflict.
