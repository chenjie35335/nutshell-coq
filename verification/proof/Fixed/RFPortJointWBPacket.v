From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortJointWBQueueRead RFPortJointWBQueuePush RFPortJointWBQueueStep.
From NutFixed Require Import RFPortJointWBQueueFields RFPortJointWBIssue RFPortJointPCOrigin
 RFPortJointWBIssueRegisters RFPortForwardDestCapture.
Module RFJointWBPacket.
Import RFPortJointWBQueueRead.RFPortJointWBQueueRead RFPortJointWBQueuePush.RFPortJointWBQueuePush
 RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem captured choices initial xs states x past issue f pkt n src :
 logged choices initial xs states (x::past) ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 Store.acc 8363%num x=decoded WriteEnable true pkt /\
 Store.acc 8419%num x=decoded WriteDest true pkt.
Proof.
 move=> Log [Sel [Write [Pos _]]].
 have [prefix [prev [i [v [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst x. have Lock:=RFJointWBIssue.history choices initial past issue Sel _ _ _ _ _ v Tail.
 have Pair:=RFJointWBFields.fields _ _ _ _ _ _ _ Sel Write Pos _ _ Tail.
 have E:=Lock Enable. have D:=Lock Destination.
 change (Store.acc 8363%num (lane_store v)=C.fit (Fuint 1) (Store.acc (output WriteEnable) issue)) in E.
 change (Store.acc 8362%num (lane_store v)=C.fit (Fuint 5) (Store.acc (output WriteDest) issue)) in D.
 rewrite (Pair WriteEnable) in E. rewrite (Pair WriteDest) in D.
 split.
 - rewrite E. exact (T.fit_idempotent _ _).
 - have Path:=path_value (RFStorage.snapshot v) _ _ _ _ RFPortForwardDestCapture.RFPortForwardDestCapture.ex_dest.
   change (Store.acc 8419%num (lane_store v)=C.fit (Fuint 5) (Store.acc 8362%num (lane_store v))) in Path.
   rewrite Path D T.fit_idempotent. exact (T.fit_idempotent _ _).
Qed.
Print Assumptions captured.
End RFJointWBPacket.
