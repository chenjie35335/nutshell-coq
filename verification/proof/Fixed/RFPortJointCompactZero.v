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
From NutFixed Require Import RFPortJointNoDestination RFPortJointKindClass RFPortJointGateForward
 RFPortJointWBEvaluate RFPortJointWBTable.
Module RFJointCompactZero.
Import RFJointNoDestination RFJointSignatureOne RFJointSignature RFJointTicket.
Definition same r k:=RFJointGateForward.same_bits r k &&
 has (fun a=> (RFJointDestinationCode.key a==gate k) && RFJointNoWriter.direct a) writes.
Definition selects r k:=RFJointWBEvaluate.evaluate (RFJointKindClass.query r) (RFJointKindClass.literal r)
 RFJointWBTable.bottom RFJointWBTable.table==Some (from_nat 4 k).
Definition known r:=(size (RFJointKindClass.query r)==64) && (selects r 2 || selects r 4) && has (same r) columns.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns RFJointWBTable.table.
Lemma decoded {choices phase states st te} (snap:S.snapshot choices phase states st te) r:
 RFJointKindInverse.matched (Store.acc 83858%num (C.current_values st)) r ->
 size (RFJointKindClass.query r)=64 -> selects r 2 || selects r 4 ->
 RFJointWBEncoding.decoded Full (C.current_values st).
Proof.
 move=> Match Size Eval.
 unfold RFJointWBEncoding.decoded. case:(ForwardNodes.CSRRead.enabled _ _);last reflexivity.
 move/orP: Eval=>[/eqP E|/eqP E].
 - exists 2. split;first by left.
   exact (RFJointWBTable.selected snap _ _ _ Size Match E).
 - exists 4. split;first by right.
   exact (RFJointWBTable.selected snap _ _ _ Size Match E).
Qed.
Theorem proven choices start xs states u w x past issue f pkt n src r:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u ->
 writer u=None ->
 is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointKindInverse.matched (Store.acc 83858%num pkt) r ->
 known r -> RFJointWBEncoding.decoded Full pkt /\ extract 11 7 (Store.acc 83858%num pkt)=zeros 5.
Proof.
 move=> Log Live None0 Fetch Packet M /andP[/andP[/eqP Size Eval] Matches].
 have [k [K /andP[Link Rows]]]:=witness _ _ _ Matches.
 have [a [A /andP[/eqP Key Direct]]]:=witness _ _ _ Rows.
 have Eq:=RFJointGuardLink.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Fetch Packet.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u.
 have Fired:=RFJointGateForward.hit (RFStorage.snapshot uv) _ _ _ K M Link Eq.
 rewrite -Key in Fired.
 have Z:=RFJointNoWriter.zero (RFStorage.snapshot uv) a Live None0 A Direct Fired.
 split;last by rewrite Eq (RFJointWBEncoding.field _ 11 7 Logic.eq_refl) in Z.
 have [q [s0 [j [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [b [pr [c [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [_ [Push _]]:=Packet.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt. exact (decoded snap r M Size Eval).
Qed.
Print Assumptions proven.
End RFJointCompactZero.
