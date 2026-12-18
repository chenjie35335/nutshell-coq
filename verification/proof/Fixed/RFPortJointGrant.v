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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointDynamic RFPortJointCycle CSRPortRS1Prior.
Module RFJointGrant.
Module H:=RFForwardHazard.
Module CYC:=RFJointCycle.
Module D:=RFJointDynamic.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition blank s:=is_zero (Store.acc 8924%num s).
Fixpoint waiting (past:seq Store.t) :=
 if past is y::ys then (if blank y then y::waiting ys else [::]) else [::].
Definition granted r x past :=
 if RFCSRIssue.issued past is Some issue then H.eligible r issue (x::waiting past) else True.
Lemma identifies prefix issue tail :
 List.Forall (fun s=>blank s=true) prefix ->
 RFCSRIssue.issued (prefix++issue::tail)=Some issue ->
 waiting (prefix++issue::tail)=prefix.
Proof.
 move=> Clear. induction Clear as [|a prefix A L IH].
 - cbn [cat RFCSRIssue.issued waiting]. unfold blank.
   case E:(is_zero (Store.acc 8924%num issue));last by [].
   move=> Hit. exfalso.
   have K:forall ys v, RFCSRIssue.issued ys=Some v -> is_zero (Store.acc 8924%num v)=false.
   { elim=>[|b ys IH] v //=. case B:(is_zero (Store.acc 8924%num b)).
     - exact (IH v).
     - move=> Eq. by rewrite -(Some_inj Eq). }
   by rewrite (K tail issue Hit) in E.
 - cbn [cat RFCSRIssue.issued waiting]. unfold blank in A |- *. rewrite A.
   by move=> G; rewrite (IH G).
Qed.
Lemma issued r x past : granted r x past ->
 forall stalls issue tail, past=stalls++issue::tail ->
 List.Forall (fun z=>is_zero (Store.acc 8924%num z)=true) stalls ->
 RFCSRIssue.issued past=Some issue -> H.eligible r issue (x::stalls).
Proof.
 move=> R1 stalls issue tail Eq L G. subst past.
 unfold granted in R1. by rewrite G (identifies _ _ _ L G) in R1.
Qed.
Lemma prior incoming outgoing (Valid:RFJoint.proved outgoing) (Rule:D.realizes incoming outgoing)
 choices init start samples final u w x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start samples final (u::w::x::past) ->
 CYC.all_before incoming (w::x::past) -> granted false x past ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier outgoing (u::w::x::past) /\
 (forall stalls issue tail,past=stalls++issue::tail ->
   List.Forall (fun z=>is_zero (Store.acc 8924%num z)=true) stalls ->
   RFCSRIssue.issued past=Some issue -> H.eligible false issue (x::stalls)).
Proof.
 move=> Init Log Earlier Grant. split;last exact (issued _ _ _ Grant).
 have [p [old [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 exact (D.history incoming outgoing Valid Rule _ _ _ _ _ _ Init Tail Earlier).
Qed.
Print Assumptions prior.
End RFJointGrant.
