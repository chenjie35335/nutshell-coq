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
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import EventPortCommit EventPortCommitRegisters RFPortJointWritePulse
 RFPortJointWenCapture RFPortForwardDestCapture EdgeSnapshot.
From NutFixed Require Import RFPortJointWriteAtEX RFPortJointHazardClean RFPortJointHazardData RFPortJointWBEnable.
From NutFixed Require Import RFPortForwardOperands RFPortForwardDependency RFPortForwardLedger
 RFPortForwardHazard RFPortForwardEX RFPortJointHazardPulse RFPortJointHazardFlags
 RFPortJointHazardFire RFPortJointHazardALU RFPortJointHazardReset RFPortJointHazardEnable
 RFPortJointUnitCapture.
Module RFJointHazardLocal.
Import RFWriteback RFForwardOperands RFForwardHazard RFJointHazardEnable RFJointHazardFlags.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition safe p x:=source p true x=true ->
 fast (Store.acc 8367%num x)=true /\ RFJointWBEnable.allowed x=true.
Lemma active p x : source p true x=true -> is_zero (Store.acc 81261%num x)=false.
Proof. move/andP=>[_ N]. exact (negbTE N). Qed.
Lemma written p x : (number p x==0)=false -> running x -> source p false x=wrote (number p x) x.
Proof.
 move=> NE R. unfold wrote. rewrite R.
 change ((number p x!=0)&&(to_nat (Store.acc 8427%num x)==number p x)&&
   ~~is_zero (Store.acc 8429%num x)=true && ~~is_zero (Store.acc 8429%num x) &&
   (to_nat (Store.acc 8427%num x)==number p x)).
 by rewrite NE /= andbC.
Qed.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma bypass p :
 is_zero (Store.acc 7680%num y)=false ->
 is_zero (Store.acc 8924%num x)=false ->
 source p true x=true -> safe p x ->
 RFForwardEX.survives x y /\ (~~is_zero (Store.acc 8429%num y))=true.
Proof.
 move=> Live Iss D S0. have [Quick Allowed]:=S0 D.
 have Snap:=EdgeSnapshot.snapshot v. have Dep:=active _ _ D.
 have Fire:=RFJointHazardFire.transfer Snap Iss Dep.
 have [_ [Clear _]]:=RFJointHazardClean.clean v w Live.
 have [_ W]:=RFJointHazardPulse.captured v w Live Fire.
 split;last by rewrite W Dep Allowed.
 split;first exact Fire.
 have Value:=RFJointHazardALU.flag Snap (RFJointHazardFire.valid Snap Dep) Clear.
 have Unit:=RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v w Fire.
 unfold lane_store in *. rewrite Unit /RFForwardEX.writer /RFForwardEX.alu Value.
 by move/orP:Quick=>[/eqP ->|/eqP ->].
Qed.
Lemma stay p :
 is_zero (Store.acc 7680%num y)=false -> (number p x==0)=false ->
 source p true x=false -> wrote (number p x) y=false.
Proof.
 move=> Live NE Off. unfold wrote.
 case E:(is_zero (Store.acc 8429%num y));first by rewrite andbF.
 have Fire:=RFJointHazardPulse.fired v w E.
 have [Dest Pulse]:=RFJointHazardPulse.captured v w Live Fire.
 change ((number p x!=0)&&(to_nat (Store.acc 8419%num x)==number p x)&&
   ~~is_zero (Store.acc 81261%num x)=false) in Off.
 rewrite NE /= in Off. rewrite Dest.
 case A:(to_nat (Store.acc 8419%num x)==number p x);last by rewrite andbF.
 rewrite A /= in Off. rewrite Pulse Off in E. discriminate.
Qed.
Theorem step p :
 is_zero (Store.acc 7680%num y)=false -> running y ->
 is_zero (Store.acc 8924%num x)=false -> safe p x ->
 eligible p x [::y].
Proof.
 move=> Live R Iss OK.
 have Start:running x:=RFJointHazardReset.issue v w Live.
 have [A B]:=RFJointHazardFlags.actual (EdgeSnapshot.snapshot v) p.
 change (ex p x=source p true x && fast (Store.acc 8367%num x)) in A.
 change (wb p x=source p false x && (fast (Store.acc 8367%num x)|| ~~source p true x)) in B.
 unfold eligible. cbn zeta. case N:(number p x==0);first done.
 rewrite A B. case D:(source p true x).
 - have [Keep Pulse]:=bypass p Live Iss D OK. rewrite (proj1 (OK D)) /=.
   exists y,[::]. split;first reflexivity. split;first constructor. exact (conj Keep (conj R Pulse)).
 - have Q:List.Forall (RFForwardLedger.quiet (number p x)) [::y].
   { constructor;last constructor. exact (conj R (stay p Live N D)). }
   rewrite /= orbT andbT (written _ _ N Start).
   case P:(wrote (number p x) x);first exact (conj Q Start). exact (conj Q (conj Start P)).
Qed.
End Step.
Print Assumptions step.
End RFJointHazardLocal.
