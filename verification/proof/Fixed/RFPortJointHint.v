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
From NutFixed Require Import RFPortJointHintMask CSRPortDecoderTable.
Module RFJointHint.
Import RFJointNoDestination RFJointSignatureOne RFJointSignature RFJointTicket RFJointKindClass.
Definition fixed r:= nth r CSRPortDecoderTable.CSRPortDecoderTable.aKind 69.
Definition stronger r:=
 (size (query r)==64) && (size (query (fixed r))==64) &&
 (low 7 (query r)==low 7 (query (fixed r))) &&
 (high 52 (query r)==high 52 (query (fixed r))) &&
 (RFJointKindClass.literal r==RFJointKindClass.literal (fixed r)) && force_zero (fixed r).
Definition direct k a:=(RFJointDestinationCode.key a==gate k) && RFJointNoWriter.direct a.
Definition matches r k:=RFJointStackGate.same_bits r k && has (direct k) writes.
Definition hint r:=stronger r && has (matches r) columns.
Lemma count:size (filter hint RFJointKindBudget.remaining) = 1.
Proof. vm_compute;reflexivity. Qed.
Lemma alias word r: stronger r -> RFJointKindInverse.matched word r -> extract 11 7 word=zeros 5 ->
 RFJointDiscard.discarded word.
Proof.
 move/andP=>[/andP[/andP[/andP[/andP[/eqP A /eqP B] /eqP C] /eqP D] /eqP L] P] M Z.
 apply (RFJointKindClass.zero _ (fixed r));last exact P.
 change (RFJointKindClass.literal (fixed r)=low 64 (andB word (query (fixed r)))).
 rewrite -L -(RFJointHintMask.strengthen 7 52 _ _ Logic.eq_refl A B C D word Z).
 exact M.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem resolve choices start xs states u w x past issue f pkt n src r:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> writer u=None -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r -> hint r ->
 RFJointDiscard.discarded (Store.acc 83858%num pkt).
Proof.
 move=> Log Live None0 Fetch Packet M /andP[Str Matches].
 have [k [K /andP[Link Rows]]]:=witness _ _ _ Matches.
 have [a [A /andP[/eqP Key Test]]]:=witness _ _ _ Rows.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Packet.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u. apply (alias _ _ Str M).
 rewrite -(RFJointWBEncoding.field _ 11 7 Logic.eq_refl) -Eq.
 case Z:(extract 11 7 (Store.acc 19145%num (lane_store uv))==zeros 5);first exact (eqP Z).
 have NZ:extract 11 7 (Store.acc 19145%num (lane_store uv))<>zeros 5:=elimF eqP Z.
 have Fired:=RFJointStackGate.hit (RFStorage.snapshot uv) _ _ _ K M Link Eq NZ.
 rewrite -Key in Fired.
 exact (RFJointNoWriter.zero (RFStorage.snapshot uv) a Live None0 A Test Fired).
Qed.
Print Assumptions resolve.
End RFJointHint.
