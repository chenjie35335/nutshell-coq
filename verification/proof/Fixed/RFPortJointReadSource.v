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
From NutFixed Require Import RFPortJointReadRows RFPortLoadReference.
Module RFJointReadSource.
Import RFJointReadRows.
Definition valid k r:=(row_data r!=ReferenceLoads.output k) ||
 ((gate k \in row_flags r) && (guard k \in row_flags r)).
Lemma tags k:all (valid k) writes.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module writes.
Definition active s k:=is_zero (Store.acc (gate k) s)=false /\
 is_zero (Store.acc (guard k) s)=false.
Lemma scan k cfg s rows:all (valid k) rows ->
 RFEffect.winner cfg s rows=Some (ReferenceLoads.output k) -> active s k.
Proof.
 elim:rows=>[|r tail0 IH];first by move=> _.
 move/andP=> [V T]. cbn [RFEffect.winner].
 case E:(row_active cfg s r);last exact (IH T).
 move=> Hit. have Eq:=Some_inj Hit.
 rewrite /valid Eq eqxx /= in V. have /andP [A B]:=V.
 move/andP:E=>[G _].
 exact (conj (negbTE (elimT allP G (gate k) A)) (negbTE (elimT allP G (guard k) B))).
Qed.
Theorem source e s k: selected e s=Some (ReferenceLoads.output k) ->
 is_zero (Store.acc 11610%num s)=false /\ active s k.
Proof.
 unfold selected. case Live:(is_zero (Store.acc 11610%num s));first by [].
 move=> Sel. exact (conj Logic.eq_refl (scan _ _ _ _ (tags k) Sel)).
Qed.
Print Assumptions source.
End RFJointReadSource.
