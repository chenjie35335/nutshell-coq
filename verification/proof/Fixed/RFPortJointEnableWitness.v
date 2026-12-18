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
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortJointPCDual PCPortRegisters CSRPortQueuePush.
From NutFixed Require Import RFPortJointPCFetch CSRPortFrontendRoute FrontendPCTransport.
From NutFixed Require Import RFPortJointPCLineage RFPortJointPCFields RFPortJointPCEX RFPortJointPCControls
 RFPortJointPCIssue CSRPortLoggedIssue CSRPortDecoderPaths CSRPortQueueRead.
From NutFixed Require Import RFPortJointPCOrigin CSRPortPCQueueHistory RFPortJointEnableOrigin RFPortJointWBPacket
 RFPortJointWBQueuePush RFPortJointWBQueueRead RFPortJointWBPins.
From NutFixed Require Import RFPortJointEnablePacket RFPortJointKindTable RFPortJointKindInverse
 CSRPortDecoderTable CSRPortPriority.
Module RFJointEnableWitness.
Import RFJointKindInverse CSRPortDecoderTable.CSRPortDecoderTable.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem actual choices init start xs states x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (x::past) -> is_zero (Store.acc 8363%num x)=false ->
 exists issue f pkt n owner r,
 RFJointPCOrigin.packet past issue f pkt n owner /\
 List.In r aKind /\ writing r /\ matched (Store.acc 83858%num pkt) r.
Proof.
 move=> Init Log Live.
 have [issue [f [pkt [n [owner [Packet Wr]]]]]]:=RFJointEnablePacket.origin _ _ _ _ _ _ _ Init Log Live.
 have [p [prev [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [_ [Head _]]:=Packet.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Head) _ _ Tail.
 subst pkt.
 have [r Facts]:=RFJointKindTable.defined snap Wr.
 exists issue,f,(C.current_values st),n,owner,r. exact (conj Packet Facts).
Qed.
Print Assumptions actual.
End RFJointEnableWitness.
