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
Module CSRPortIFUTrapPacket.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortEventTrace.CSRPortEventTrace.
Import CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket.
Theorem quiet choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (v:edge_view choices phase states sample final),
 let x:=lane_store v in
 (Store.acc 8367%num x=from_nat 3 1 \/ Store.acc 8367%num x=from_nat 3 2) ->
 CSRPortEventPacked.CSRPortEventPacked.silent (origin past) /\ value Flag26 (origin past)=false /\ value Flag15 (origin past)=false /\ value Flag25 (origin past)=false.
Proof.
 move=> Init Log phase sample final v x Slow.
 case Src:(origin past)=>[[pkt p]|];last by repeat split.
 have Route:=CSRPortIFUTrapOwner.CSRPortIFUTrapOwner.source _ _ _ _ _ _ Init Log _ _ _ v pkt p Src.
 unfold x in Slow. rewrite Route in Slow.
 have [ph [st [te [ss [Snap Eq]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Src.
 subst pkt.
 have [Clear Kind]:=CSRPortIFUSlowDecode.CSRPortIFUSlowDecode.ordinary Snap p Slow.
 have [Q [A P]]:=CSRPortIFUIntrFlags.CSRPortIFUIntrFlags.silent Snap p Clear.
 exact (conj Q (conj A (conj P (CSRPortIFUTrapInvalid.CSRPortIFUTrapInvalid.accepted Snap p Kind)))).
Qed.
Print Assumptions quiet.
End CSRPortIFUTrapPacket.
