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
From NutFixed Require Import RFPortJointHintMask CSRPortDecoderTable ForwardNodes.
From NutFixed Require Import RFPortJointCLinkGate RFPortJointWBSkip RFPortJointSignatureMask.
From NutFixed Require Import RFPortJointCLink RFPortJointMoveGate RFPortJointAlternate.
Module RFJointMoveCase.
Import RFJointNoDestination RFJointSignatureOne RFJointSignature RFJointTicket RFJointKindClass.
Definition subsumed r:=
 nth r CSRPortDecoderTable.CSRPortDecoderTable.aKind
    (if nth false (RFJointKindClass.literal r) 12 then 93 else 90).
Definition agrees r k:=RFJointMoveGate.same_bits r k &&
 RFJointWBSkip.second (gate k) &&
 (RFJointWBSkip.answer k==Some (from_nat 4 2)) &&
 has (fun a=>(RFJointDestinationCode.key a==gate k) && RFJointNoWriter.direct a) writes.
Definition residual r:=RFJointCLink.compatible 2 57 r (subsumed r) &&
 (force_zero (subsumed r) || RFJointCLink.call (subsumed r)) &&
 has (agrees r) columns.
Definition grouped r:= RFJointCLink.call r || residual r.
Lemma count:size(filter grouped RFJointKindBudget.remaining) = 3.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem resolve choices start xs states u w x past issue f pkt n src r:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> writer u=None -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r -> grouped r ->
 RFJointAlternate.handled x past.
Proof.
 move=> Log Live No Fetch Packet M Group.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Packet.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u.
 move/orP:Group=>[L|/andP[/andP[Alias Mode] Matches]].
 - right. exists issue,f,pkt,n,src. split;first exact Packet.
   exact (RFJointCLink.link (RFStorage.snapshot uv) _ _ Eq No M L).
 case R:(extract 6 2 (Store.acc 19145%num (lane_store uv))==zeros 5).
 - have Field:=eqP R. rewrite Eq (RFJointWBEncoding.field _ 6 2 Logic.eq_refl) in Field.
   have Base:=RFJointCLink.tighten _ _ _ 2 57 Logic.eq_refl Alias M Field.
   right. exists issue,f,pkt,n,src. split;first exact Packet.
   move/orP:Mode=>[F|L];first exact (RFJointKindClass.zero _ _ Base F).
   exact (RFJointCLink.link (RFStorage.snapshot uv) _ _ Eq No Base L).
 have NZ:extract 6 2 (Store.acc 19145%num (lane_store uv))<>zeros 5:=elimF eqP R.
 have [k [K /andP[/andP[/andP[Link Q] /eqP Eval] Rows]]]:=witness _ _ _ Matches.
 have [a [A /andP[/eqP Key Test]]]:=witness _ _ _ Rows.
 have Fired:=RFJointMoveGate.hit (RFStorage.snapshot uv) _ _ _ K M Link Eq NZ. rewrite -Key in Fired.
 have Zero:=RFJointNoWriter.zero (RFStorage.snapshot uv) a Live No A Test Fired.
 rewrite Eq in NZ Zero. rewrite (RFJointWBEncoding.field _ 11 7 Logic.eq_refl) in Zero.
 left. right. exists issue,f,pkt,n,src. split;first exact Packet. split;last exact Zero.
 have [q [s0 [j [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [b [pr [c [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [_ [Push _]]:=Packet.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
      (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt. unfold RFJointWBEncoding.decoded.
 case:(ForwardNodes.CSRRead.enabled _ _);last reflexivity.
 exists 2. split;first by left.
 apply (RFJointWBSkip.selected snap k _ K (RFJointMoveGate.equal _ _ _ M Link));last exact Eval.
 by rewrite /RFJointWBSkip.hi /RFJointWBSkip.lo /RFJointWBSkip.bad Q.
Qed.
Print Assumptions resolve.
End RFJointMoveCase.
