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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointKindInverse.
From NutFixed Require Import RFPortJointGuardLink RFPortJointNoWriter RFPortJointDestinationCode
 RFPortJointSignature RFPortJointWBEncoding RFPortJointWBWidth RFPortJointDiscard RFPortJointZeroFormat.
From NutFixed Require Import RFPortJointNoDestination RFPortJointGateForward RFPortJointGuardedWriter.
From NutFixed Require Import RFPortJointReportRows RFPortJointReportStep RFPortJointGateReject RFPortJointKindBudget RFPortJointCompactZero.
Module RFJointReportClass.
Import RFJointNoDestination RFJointSignatureOne RFJointSignature RFJointReportRows.
Definition track k a z:=(gate k==decode z) && (RFJointGuardedWriter.control a==permit z).
Definition label k a:=RFJointGateReject.cell k a && has (track k a) rows.
Definition identifies r k:=RFJointGateForward.same_bits r k && has (label k) writes.
Definition load r:=RFJointGuardLink.full r && has (identifies r) columns.
Definition rest:=filter (fun r=> ~~(RFJointCompactZero.known r || load r)) RFJointKindBudget.remaining.
Lemma counts: let t:=RFJointKindBudget.remaining in
 [::size t;size (filter RFJointCompactZero.known t);size (filter load t);size rest] = [::30;2;7;21].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns rows.
Theorem actual choices start xs states u w x past issue f pkt n src r:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> writer u=None -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r ->
 ~ RFJointDiscard.zero_field (Store.acc 83858%num pkt) -> load r ->
 exists z,List.In z rows /\ RFJointReportStep.blocked u z.
Proof.
 move=> Log Live None0 Fetch Packet M NZ /andP[Full Matches].
 have [k [K /andP[Link Rows]]]:=witness _ _ _ Matches.
 have [a [A /andP[/andP[/eqP Key G] Tags]]]:=witness _ _ _ Rows.
 have [z [Z /andP[/eqP Dec /eqP Ctl]]]:=witness _ _ _ Tags.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Packet.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u.
 have Fired:=RFJointGateForward.hit (RFStorage.snapshot uv) _ _ _ K M Link Eq.
 exists z. split;first exact Z. unfold RFJointReportStep.blocked. rewrite -Dec -Ctl.
 split;first exact Fired.
 case Pause:(is_zero (Store.acc (RFJointGuardedWriter.control a) (lane_store uv)));first reflexivity.
 rewrite -Key in Fired.
 have Zero:=RFJointGuardedWriter.zero (RFStorage.snapshot uv) a Live None0 A G Fired Pause.
 exfalso. apply NZ. split;first exact (RFJointGuardLink.long _ _ M Full).
 by rewrite Eq (RFJointWBEncoding.field _ 11 7 Logic.eq_refl) in Zero.
Qed.
Print Assumptions actual.
End RFJointReportClass.
