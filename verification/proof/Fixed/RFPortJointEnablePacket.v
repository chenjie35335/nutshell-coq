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
Module RFJointEnablePacket.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma queue choices init start past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall xs states issue,logged choices start xs states past ->
 RFCSRIssue.issued past=Some issue ->
 exists f pkt, Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f /\ RFCSRPush.issued f past=Some (pkt,true).
Proof.
 move=> Init. induction past as [|s rest IH];first by move=> xs states issue Log.
 move=> xs states issue Log. cbn [RFCSRIssue.issued].
 case Hit:(is_zero (Store.acc 8924%num s))=>E.
 - have [p [prev [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [f [pkt [Pos Head]]]:=IH _ _ _ Tail E.
   exists f,pkt. split;first exact Pos. cbn [RFCSRPush.issued]. by rewrite Hit.
 - have Eq:=Some_inj E. subst issue.
   have [f [pkt [Pos [_ Head]]]]:=CSRPortPCQueueHistory.CSRPortPCQueueHistory.issue _ _ _ _ _ _ _ Init Log Hit.
   exists f,pkt. split;first exact Pos. cbn [RFCSRPush.issued]. by rewrite Hit.
Qed.
Theorem origin choices init start xs states x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (x::past) -> is_zero (Store.acc 8363%num x)=false ->
 exists issue f pkt n src,RFJointPCOrigin.packet past issue f pkt n src /\
 ~~is_zero (RFJointWBPins.writes pkt).
Proof.
 move=> Init Log Live.
 have [p [prev [i [v [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite X in Live.
 have [issue Sent]:=RFJointEnableOrigin.issue _ _ _ _ Init _ _ _ _ _ v Tail Live.
 have [f [pkt [Pos Head]]]:=queue _ _ _ _ Init _ _ _ Tail Sent.
 have [_ [pre [post [n [src [Cut [At _]]]]]]]:=RFJointPCLineage.issued _ _ _ Init _ _ _ _ Head _ _ Tail.
 have Packet:RFJointPCOrigin.packet past issue f pkt n src.
 { split;first exact Sent. split;first exact Head. split;first exact Pos.
   exists pre,post. exact (conj Cut At). }
 exists issue,f,pkt,n,src. split;first exact Packet.
 have [Write _]:=RFJointWBPacket.captured _ _ _ _ _ _ _ _ _ _ _ Log Packet.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Head) _ _ Tail.
 subst pkt. rewrite -X Write in Live.
 change (is_zero (C.fit (Fuint 1) (Store.acc 3343%num (C.current_values st)))=false) in Live.
 have Fit:C.fit (Fuint 1) (RFJointWBPins.writes (C.current_values st))=RFJointWBPins.writes (C.current_values st)
   :=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 2 2 _).
 rewrite (RFJointWBPins.intent snap) Fit in Live. exact (negbT Live).
Qed.
Print Assumptions origin.
End RFJointEnablePacket.
