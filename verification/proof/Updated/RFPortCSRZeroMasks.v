From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutUpdated Require Import RFPortCSR64 RFPortCSRScope.
Module RFCSRZeroMasks.
Import CSRRead CSRColumns.
(* Event selectors and high-performance counters with a hardwired zero
   read mask. Local data agreement does not resolve instruction legality. *)
Definition addresses := map (from_nat 12) (iota 803 29 ++ iota 2819 29).
Definition clear_field y :=
 match y with Some (Lit w v) => (w==64) && (v==zeros 64) | _=>false end.
Definition missing (y:option CSRDUT.row) := if y is Some _ then false else true.
Definition check k a :=
 (a != from_nat 12 833) && clear_field (CSRBank.lookup a (mask k)) &&
 missing (CSRDUT.lookup a CSRBinding.entries).
Lemma listed : (size addresses==58) && uniq addresses && all (fun a=>a \in RFCSRScope.only_front) addresses.
Proof. vm_compute. reflexivity. Qed.
Lemma table k : all (check k) addresses.
Proof. case:k;vm_compute;reflexivity. Qed.
Lemma value s y : clear_field y -> CSRBank.pick s y=zeros 64.
Proof.
 case:y=>[[x|w v]|] //=. move/andP=>[/eqP W /eqP V]. subst w v. reflexivity.
Qed.
Lemma absent y : missing y -> y=None.
Proof. by case:y. Qed.
Lemma hidden a n : CSRVisible.mask a=zeros n -> forall j, CSRVisible.shown a j=false.
Proof.
 move=> M j. rewrite /CSRVisible.shown M /CSRVisible.bit /zeros nth_nseq.
 by case:(j<n);rewrite andbF.
Qed.
Lemma silent a n : CSRVisible.mask a=zeros n -> CSRVisible.coherent a CSRVisible.empty.
Proof.
 move=> H i Bound. rewrite (hidden _ _ H i).
 rewrite (hidden CSRVisible.empty 0 Logic.eq_refl i).
 by split; [discriminate|split;[discriminate|move=> _;discriminate]].
Qed.
Local Opaque addresses mask CSRBinding.entries.
Theorem coherent k s d : Store.acc 19671%num s \in addresses ->
 CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) d).
Proof.
 move=> Addr. have /andP [/andP [NE Field] Drop]:=allP (table k) _ Addr.
 rewrite /CSRActual.dut_source (absent _ Drop).
 rewrite /RFCSR64.old_state (negPf NE) andFb.
 case:(CSRHas.implemented _).
 - apply (silent _ 64). exact (value _ _ Field).
 - apply (silent _ 0). reflexivity.
Qed.
Print Assumptions listed.
Print Assumptions coherent.
End RFCSRZeroMasks.
