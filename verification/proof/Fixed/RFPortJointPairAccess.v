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
From NutFixed Require Import RFPortJointPCOrigin RFPortJointWBResult RFPortJointTicket RFPortJointDestinationISA
 CSRPortThreeView EventPortSignals CSRPortQueueRead CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointLoadFU RFPortJointLoadPattern RFPortJointWBSource RFPortLoadReference
 CSRPortIssueRegisters CSRPortDecoderFault RFPortLoadHistoryControl RFPortJointActive.
From NutFixed Require Import RFPortJointLoadBytes
 RFPortLoadHistoryIssue RFPortLoadHistoryOffset.
From NutFixed Require Import RFPortJointGrant RFPortJointOperands RFPortJointLoadSrc RFPortJointLoadRS1
 RFPortForwardQueueFields RFPortForwardHazard CSRPortLoggedPacket.
From NutFixed Require RFPortForwardQueueRead.
From NutFixed Require Import RFPortJointSignatureOne RFPortJointPairKind RFPortJointPairRouting.
From NutFixed Require Import RFPortJointGranted RFPortJointPairOwner RFPortJointLoadGrant.
From NutFixed Require Import RFPortJointTimeline.
From NutFixed Require Import RFPortJointPairPrime RFPortJointPairSelectors.
Module RFJointPairAccess.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition held s:=is_zero (Store.acc 8924%num s)=true.
Lemma skip xs tail : List.Forall held xs -> RFCSRIssue.issued (xs++tail)=RFCSRIssue.issued tail.
Proof.
 elim:xs=>[|x xs IH] H;first reflexivity.
 have E:=List.Forall_inv H. unfold held in E.
 cbn [RFCSRIssue.issued cat]. by rewrite E (IH (List.Forall_inv_tail H)).
Qed.
Definition issued row r u:=RFJointOperands.access (to_nat (Store.acc (RFJointPairPrime.chosen r (row_data row)) u)) r.
Lemma access_at row u w x older issue i:
 RFCSRIssue.issued older=Some issue -> RFJointPairOwner.source row u issue ->
 wrote i w=true -> (forall r,RFJointGrant.granted r x older) ->
 forall newer launch past, x::older=newer++launch::past ->
 List.Forall held (behead (newer++[::launch])) ->
 forall r, issued row r u w newer launch past.
Proof.
 move=> Issued [K [A [L B]]] Hit Grants newer launch past Split Quiet r.
 set blocked:=behead (newer++[::launch]) in Quiet.
 have [Relation Same]:=RFJointTimeline.boundary _ x older newer launch past Split.
 have Sel:=Issued. rewrite Relation (skip _ _ Quiet) in Sel.
 have [stalls [tail [Cut Empty]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Sel.
 have Seen:older=(blocked++stalls)++issue::tail by rewrite Relation Cut catA.
 have Rest:List.Forall held (blocked++stalls).
 { exact (RFJointTimeline.combine _ held _ _ Quiet Empty). }
 have Grant:=RFJointGrant.issued _ _ _ (Grants r) _ _ _ Seen Rest Issued.
 exists stalls,issue,tail. split;first exact Cut. split;first exact Sel.
 split;first by destruct r;[exact L|exact K].
 split.
 - destruct r.
   + change (to_nat (Store.acc 8498%num issue)=to_nat (Store.acc (RFJointPairPrime.chosen true (row_data row)) u)). by rewrite B.
   + change (to_nat (Store.acc 8499%num issue)=to_nat (Store.acc (RFJointPairPrime.chosen false (row_data row)) u)). by rewrite A.
 split;first exact (RFJointLoadGrant.running _ _ Hit).
 rewrite (Same stalls). exact Grant.
Qed.
Theorem actual choices inputs start xs states u w x past row e :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 RFJointSignatureOne.writer u=Some row -> row_data row \in RFJointPairKind.outputs ->
 (forall issue f pkt n src,RFJointPCOrigin.packet past issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt) ->
 wrote (index e) w=true ->
 forall newer launch tail, x::past=newer++launch::tail ->
 List.Forall held (behead (newer++[::launch])) ->
 forall r, issued row r u w newer launch tail.
Proof.
 move=> Init Log Live NZ Writer Reg Normal Hit.
 have [owner [Seen Source]]:=RFJointPairOwner.actual choices inputs start xs states u w x past row Init Log Live NZ Writer Reg Normal.
 exact (access_at row _ _ _ _ _ _ Seen Source Hit
   (fun r=>RFJointGranted.actual choices _ start xs states u w x past r Init Log Live)).
Qed.
Print Assumptions actual.
End RFJointPairAccess.
