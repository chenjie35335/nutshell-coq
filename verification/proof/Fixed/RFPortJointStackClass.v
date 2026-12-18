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
From NutFixed Require Import RFPortJointStackGate RFPortJointReportClass RFPortJointKindClass.
Module RFJointStackClass.
Import RFJointNoDestination RFJointSignatureOne RFJointSignature RFJointReportRows RFJointTicket.
Definition tracked k a:=(RFJointDestinationCode.key a==gate k) &&
 (RFJointNoWriter.direct a || (RFJointGuardedWriter.guarded a && has (RFJointReportClass.track k a) rows)).
Definition maps r k:=RFJointStackGate.same_bits r k && has (tracked k) writes.
Definition family r:=(size (RFJointKindClass.query r)==64) &&
 (RFJointCompactZero.selects r 2 || RFJointCompactZero.selects r 4) && has (maps r) columns.
Lemma count:size(filter family RFJointKindBudget.remaining) = 3.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns rows.
Theorem resolve choices start xs states u w x past issue f pkt n src r:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> writer u=None -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r -> family r ->
 (forall z,List.In z rows -> ~RFJointReportStep.blocked u z) ->
 RFJointWBEncoding.decoded Full pkt /\ extract 11 7 (Store.acc 83858%num pkt)=zeros 5.
Proof.
 move=> Log Live None0 Fetch Packet M /andP[/andP[/eqP Size Eval] Matches] Permit.
 have [k [K /andP[Link Rows]]]:=witness _ _ _ Matches.
 have [a [A /andP[/eqP Key Test]]]:=witness _ _ _ Rows.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Packet.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u.
 split.
 - have [q [s0 [j [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have [b [pr [c [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
   have [_ [Push _]]:=Packet.
   have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
      (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
   subst pkt. exact (RFJointCompactZero.decoded snap r M Size Eval).
 - rewrite -(RFJointWBEncoding.field _ 11 7 Logic.eq_refl) -Eq.
   case Z:(extract 11 7 (Store.acc 19145%num (lane_store uv))==zeros 5);first exact (eqP Z).
   have NZ:extract 11 7 (Store.acc 19145%num (lane_store uv))<>zeros 5:=elimF eqP Z.
   have Fired:=RFJointStackGate.hit (RFStorage.snapshot uv) _ _ _ K M Link Eq NZ.
   rewrite -Key in Fired.
   move/orP:Test=>[Direct|/andP[G Tags]].
   + exact (RFJointNoWriter.zero (RFStorage.snapshot uv) a Live None0 A Direct Fired).
   have [z [InZ /andP[/eqP Dec /eqP Ctl]]]:=witness _ _ _ Tags.
   case Pause:(is_zero (Store.acc (RFJointGuardedWriter.control a) (lane_store uv))).
   + exfalso. apply (Permit z InZ). unfold RFJointReportStep.blocked.
     rewrite -Dec -Key -Ctl. exact (conj Fired Pause).
   exact (RFJointGuardedWriter.zero (RFStorage.snapshot uv) a Live None0 A G Fired Pause).
Qed.
Print Assumptions resolve.
End RFJointStackClass.
