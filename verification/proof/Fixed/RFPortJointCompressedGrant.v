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
From NutFixed Require Import RFPortJointLoadGrant RFPortJointLoadPair RFPortJointCompressedIndex RFPortJointCompressedLiteral
 RFPortJointCompressedBytes RFPortJointCompressedSrc RFPortJointReadSource RFPortJointDestinationPick RFPortJointDestPrime RFPortJointSignature.
Module RFJointCompressedGrant.
Import RFPortForwardQueueRead.RFPortForwardQueueRead.
Definition number (sp:bool) u:=if sp then 2 else to_nat (Store.acc 56717%num u).
Lemma bridge sp u w newer x older :
 RFJointOperands.access (number sp u) false w newer x older ->
 RFJointLoadPair.issue sp u w newer x older.
Proof.
 move=> H. destruct sp;first exact (conj I H).
 eexists. split;first by left. split;first reflexivity. exact H.
Qed.
Lemma index_value {choices phase states st te} (snap:S.snapshot choices phase states st te) e sp :
 let s:=C.current_values st in selected e s=Some (ReferenceLoads.output (RFJointCompressedBytes.key sp)) ->
 to_nat (RFJointCompressedSrc.address sp (Store.acc 19145%num s))=number sp s.
Proof.
 move=> s Sel. destruct sp;first reflexivity.
 have [Live [Pulse _]]:=RFJointReadSource.source _ _ _ Sel.
 have H:=RFJointCompressedIndex.register snap (RFJointCompressedLiteral.row false) Live
  (RFJointCompressedLiteral.present false) Pulse.
 have R:RFJointDestinationPick.pick (RFJointSignature.gate (RFJointCompressedLiteral.row false)) None RFJointDestPrime.first=Some (9,7) by reflexivity.
 rewrite R in H. change (to_nat (extract 9 7 (Store.acc 19145%num s)++[::true;false])=to_nat (Store.acc 56717%num s)).
 by rewrite H.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem granted choices inputs start xs states u w x sent past e sp:
 let op:=RFJointCompressedBytes.key sp in
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::sent::past) ->
 RFJointActive.valid u -> RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 selected e u=Some (ReferenceLoads.output op) ->
 (forall issue f pkt n src,RFJointPCOrigin.packet (sent::past) issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt) ->
 is_zero (Store.acc 8924%num sent)=true ->
 wrote (index e) w=true -> RFJointGrant.granted false x (sent::past) ->
 RFJointLoadPair.issue sp u w [::x] sent past.
Proof.
 move=> op Init Log Live NZ Sel Normal Held Hit Hazard.
 have [issue [f [pkt [n [src [Origin Eq]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Live NZ.
 have OK:=Normal _ _ _ _ _ Origin.
 have [Issued [Push [Pos _]]]:=Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u x.
 have Pattern:=RFJointLoadPattern.selected_word (RFStorage.snapshot uv) e op _ Sel Eq.
 have [Kind Addr]:=RFJointCompressedSrc.fields snap sp Pattern OK.
 have R:=index_value (RFStorage.snapshot uv) e sp Sel.
 have FF:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Pos _ _ Old.
 have Pulse:RFCSRIssue.issued past=Some issue by move:Issued;cbn [RFCSRIssue.issued];rewrite Held.
 have [stalls [tail [Split Quiet]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Pulse.
 have Qs:List.Forall (fun z=>is_zero (Store.acc 8924%num z)=true) (sent::stalls)
   by constructor;assumption.
 have G:=RFJointGrant.issued _ _ _ Hazard (sent::stalls) issue tail
    (f_equal (cons sent) Split) Qs Issued.
 apply bridge. exists stalls,issue,tail. split;first exact Split. split;first exact Pulse.
 split;first exact (Logic.eq_trans (FF Kind1) Kind). split.
 - change (to_nat (Store.acc 8499%num issue)=number sp (lane_store uv)).
   have Y:Store.acc 8499%num issue=RFJointCompressedSrc.address sp (low 32 (Store.acc 83858%num (C.current_values st))):=
     Logic.eq_trans (FF Src1) Addr.
   unfold lane_store in *;by rewrite Y -R Eq.
 - exact (conj (RFJointLoadGrant.running _ _ Hit) G).
Qed.
Print Assumptions granted.
End RFJointCompressedGrant.
