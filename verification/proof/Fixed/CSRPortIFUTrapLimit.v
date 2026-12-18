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
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortDecoderPaths CSRPortNonzero CSRPortQueueRead
 CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedIssue
 RFPortObservation RFPortCSRHistory EventPortSignals CSRPortHistoryExtras RFPortProduct.
From NutFixed Require Import DUTAdd64Cone CSRPortEventClear CSRPortEventTrace CSRPortDecoderOverride CSRPortDecoderFault.
From NutFixed Require Import PCPortQueue CSRPortQueueCursor CSRPortEventPacket.
From NutFixed Require Import CSRPortEventPacked CSRPortEventQueueRead CSRPortIFUIntrFlags CSRPortIFUTrapInvalid
 CSRPortIFUTrapOwner CSRPortIFUSlowDecode.
From NutFixed Require Import CSRPortIFUTrapPacket CSRPortIFUTrapLocal CSRPortIFUTrapData CSRPortTrapPulse ActualEdgeSnapshot.
Module CSRPortIFUTrapLimit.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortEventPacked.CSRPortEventPacked.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem inactive choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (v:edge_view choices phase states sample final),
 let x:=lane_store v in
 (Store.acc 8367%num x=from_nat 3 1 \/ Store.acc 8367%num x=from_nat 3 2) ->
 is_zero (Store.acc 76041%num x)=true -> CSRPortIFUTrapData.CSRPortIFUTrapData.safe x ->
 is_zero (Store.acc 77895%num x)=true.
Proof.
 move=> Init Log phase sample final v x Slow Off [ST [LD [LP SP]]].
 have [Quiet [Acc [Page Bad]]]:=CSRPortIFUTrapPacket.CSRPortIFUTrapPacket.quiet _ _ _ _ _ _ Init Log _ _ _ v Slow.
 have [IL [BR [M [U S0]]]]:=CSRPortIFUTrapLocal.CSRPortIFUTrapLocal.quiet v Off.
 have Sync:=@synchronous _ _ _ _ _ _ Init Log _ _ _ v.
 have Async:=@asynchronous _ _ _ _ _ _ Init Log _ _ _ v Quiet.
 unfold x in ST,LD,LP,SP |- *.
 rewrite /ex Acc Page Bad IL BR M U S0 LD ST LP SP in Sync.
 have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.pulse (ActualEdgeSnapshot.snap v).
 cbn zeta in Pulse. unfold lane_store in Sync,Async |- *.
 rewrite /CSRPortTrapPulse.CSRPortTrapPulse.sync /CSRPortTrapPulse.CSRPortTrapPulse.irq Sync Async in Pulse.
 have N:CSRPortData.CSRPortData.active (C.current_values (view_state v)) 77895%num=false:=Pulse.
 by move:N;rewrite /CSRPortData.CSRPortData.active;case:(is_zero _).
Qed.
Print Assumptions inactive.
End CSRPortIFUTrapLimit.
