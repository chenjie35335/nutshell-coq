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
From NutFixed Require Import RFPortJointTicket RFPortJointWBPins RFPortJointWBArms RFPortJointWBBus
 RFPortJointWBSelector RFPortJointWBPrime ForwardNodes.
Module RFJointWBEncoding.
Import RFJointTicket RFJointWBPins.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition selector f k := match f with
 | Full=>k = 2 \/ k = 4
 | PrimeLow=>k = 7
 | PrimeHigh=>k = 6
 | Link=>k = 8
 | Stack=>k = 9
 | NoneWritten=>False end.
Definition decoded f (s:Store.t):=
 if ForwardNodes.CSRRead.enabled s 85479%num then
 exists k, selector f k /\ Store.acc 85771%num s=from_nat 4 k
 else f=Full.
Lemma allowed f k:selector f k -> List.In k RFJointWBSelector.allowed.
Proof.
 destruct f;unfold selector,RFJointWBSelector.allowed;cbn [List.In]; intuition congruence.
Qed.
Lemma field b h l:h+1<=32 -> extract h l (low 32 b)=extract h l b.
Proof. by move=> Bound;rewrite /extract (low_low _ Bound). Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary.
Lemma value k f u s:
 selector f k -> Store.acc 19145%num u=low 32 (Store.acc 83858%num s) ->
 to_nat (C.fit (Fuint 5) (RFJointWBArms.payload s k))=RFJointTicket.rd u f.
Proof.
 move=> Kind Eq. destruct f;unfold selector in Kind;try contradiction.
 - subst k. reflexivity.
 - subst k. reflexivity.
 - have E:extract 11 7 (Store.acc 19145%num u)=extract 11 7 (Store.acc 83858%num s)
     by rewrite Eq (field _ 11 7 Logic.eq_refl).
   unfold RFJointTicket.rd. cbn zeta. rewrite E.
   destruct Kind as [-> | ->];unfold RFJointWBArms.payload,RFJointWBBus.result,RFJointWBArms.full;
   by rewrite (T.fit_at_width 5 _ (size_extract 11 7 _)).
 - subst k. unfold RFJointTicket.rd. cbn zeta. rewrite Eq (field _ 4 2 Logic.eq_refl).
   change (to_nat (C.fit (Fuint 5) (extract 4 2 (Store.acc 83858%num s)++[::true;false]))=
           to_nat (extract 4 2 (Store.acc 83858%num s)++[::true;false])).
   by rewrite T.fit_at_width // size_cat size_extract.
 - subst k. unfold RFJointTicket.rd. cbn zeta. rewrite Eq (field _ 9 7 Logic.eq_refl).
   change (to_nat (C.fit (Fuint 5) (extract 9 7 (Store.acc 83858%num s)++[::true;false]))=
           to_nat (extract 9 7 (Store.acc 83858%num s)++[::true;false])).
   by rewrite T.fit_at_width // size_cat size_extract.
Qed.
Theorem actual {choices phase states st te} (snap:S.snapshot choices phase states st te) f u:
 let s:=C.current_values st in
 decoded f s -> Store.acc 19145%num u=low 32 (Store.acc 83858%num s) ->
 to_nat (RFJointWBPins.rd s)=RFJointTicket.rd u f.
Proof.
 move=> s. unfold decoded,RFJointWBPins.rd.
 case:(ForwardNodes.CSRRead.enabled s 85479%num).
 - move=> [k [Kind Code]] Eq.
   have A:=RFJointWBArms.actual snap k (allowed _ _ Kind) Code.
   rewrite A. exact (value k f u s Kind Eq).
 - move=> -> Eq. unfold RFJointTicket.rd. cbn zeta. by rewrite Eq (field _ 11 7 Logic.eq_refl).
Qed.
Print Assumptions actual.
End RFJointWBEncoding.
