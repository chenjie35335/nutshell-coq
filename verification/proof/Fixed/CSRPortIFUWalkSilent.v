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
From NutFixed Require Import CSRPortIFUWalkGate RFPortJointClockPins CSRPortIFUTrapLimit.
Module CSRPortIFUWalkSilent.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem quiet choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (v:edge_view choices phase states sample final),
 let x:=lane_store v in
 Store.acc 8367%num x=from_nat 3 1 -> Store.acc 80464%num x=[::false] ->
 Store.acc 80187%num x=[::false] -> Store.acc 80186%num x=[::false] ->
 is_zero (Store.acc 77895%num x)=true.
Proof.
 move=> Init Log phase sample final v x Unit PF LD ST.
 have snap:=ActualEdgeSnapshot.snap v.
 have Off:=CSRPortIFUWalkGate.CSRPortIFUWalkGate.inactive v Unit.
 unfold x,lane_store in PF,LD,ST.
 rewrite (RFJointClockPins.page snap) in PF.
 have L:Store.acc 76024%num x=[::false] by rewrite /x /lane_store (path_value snap _ _ _ _ RFJointClockPins.p76024) LD.
 have S0:Store.acc 76021%num x=[::false] by rewrite /x /lane_store (path_value snap _ _ _ _ RFJointClockPins.p76021) ST.
 have Safe:=CSRPortIFUTrapData.CSRPortIFUTrapData.lsu snap PF L S0.
 exact (CSRPortIFUTrapLimit.CSRPortIFUTrapLimit.inactive _ _ _ _ _ _ Init Log _ _ _ v (or_introl Unit) Off Safe).
Qed.
Print Assumptions quiet.
End CSRPortIFUWalkSilent.
