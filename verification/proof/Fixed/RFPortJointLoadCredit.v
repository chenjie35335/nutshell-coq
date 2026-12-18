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
From NutFixed Require Import RFPortJointRecognized RFPortJointLoadSlot RFPortJointLoadQuiet
 RFPortJointLoadPolicy RFPortLoadReference RFPortLoadISAName.
From NutFixed Require Import RFPortJointLoadPair RFPortJointLoadIdle RFPortJointIdleHistory RFPortJointLoadFlight RFPortJointNarrow RFPortLoadEffects.
From NutFixed Require Import RFPortJointLoadTime RFPortJointLoadClock RFPortJointGrant RFPortJointWaitHistory
 RFPortJointLoadWindow RFPortJointLoadLedger RFPortJointLoadPulse RFPortJointLoadDispatch RFPortJointLoadIssue.
From NutFixed Require Import RFPortJointLoadLocks RFPortJointClearHistory RFPortLoadHistoryControl.
From NutFixed Require Import RFPortJointReadOwner RFPortJointAllNarrow RFPortJointReadHistory.
From NutFixed Require Import RFPortJointBalancedLoad RFPortJointLoadAge RFPortJointGranted.
Module RFJointLoadCredit.
Import ReferenceLoads RFJointLoadLedger RFJointLoadPulse RFJointLoadClock RFJointBalancedLoad.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
(* Only the reporter occupancy vs. retirement pulse remains at the transfer.
   Empty prefixes are excluded by the actual response-state history. *)
Definition account op d older:=
 if RFLoadControl.narrow op then balance (head d older) (behead older) else balance d older.
Definition request e u (_:Store.t) past :=
 match past with
 | [::]=>False
 | d::older=>exists isa,let op:=RFLoadISAName.correct_reference_op isa in
    selected e u=Some (output op) /\ account op d older
 end.
Lemma credit op d older :
 (if RFLoadControl.narrow op then 1<size older else 0<size older) ->
 RFJointGrant.granted false d older ->
 account op d older -> timing op d older.
Proof.
 unfold account,timing,RFLoadControl.narrow.
 case:(byte_kind op)=>[k|].
 - case:older=>[|s [|a ys]] //= _ G B. exists s,a,ys. by split;last split.
 - case:older=>[|a ys] //= _ _ B. exists a,ys. by split.
Qed.
Theorem derived base rest effects choices inputs :
 lo_assumptions_along choices inputs ->
 RFJointRecognized.command choices inputs (RFJointLoadPolicy.combined base request rest effects) ->
 RFJointRecognized.command choices inputs (RFJointLoadPolicy.combined base RFJointBalancedLoad.load rest effects).
Proof.
 move=> Along Source start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Front Route]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Front.
 move=> lane row In Id Writer Select Hit Mode Prior.
 have [PC|[L|Other]]:=Route lane row In Id Writer Select Hit Mode Prior.
 - by left.
 - have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
     by rewrite -Id; exact (RFJointTicket.nonzero lane In).
   move:L=>[isa]. cbn zeta. move=>[Sel Time].
   have Age:=RFJointLoadAge.actual choices inputs start xs states u w x older tail lane
      (RFLoadISAName.correct_reference_op isa) Along Init Seq Log Valid Fire NZ Front Sel.
   have Grant:=RFJointGranted.actual choices _ start xs states u w x older false Init Log Valid.
   right. left. exists isa. exact (conj Sel (credit _ _ _ Age Grant Time)).
 - by right;right.
Qed.
Print Assumptions derived.
End RFJointLoadCredit.
