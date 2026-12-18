From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortReserved CSRPortIRQMasks CSRPortWindow.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortData.CSRPortData
 CSRPortSilent.CSRPortSilent CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortWindow.CSRPortWindow.
From NutFixed Require Import CSRPortGuardShape CSRPortGuardPolicy.
From NutFixed Require CSRPortIRQClosure.
Module CSRPortDelegationShape.
Import CSRPortGuardShape.CSRPortGuardShape CSRPortGuardPolicy.CSRPortGuardPolicy.
Lemma raw d m k : shape m (norm d) -> size k=64 -> andB m k=zeros 64 ->
 inter d k=zeros 64.
Proof.
 move=> Mask L K.
 have H:=empty _ _ _ Mask L K.
 rewrite (CSRPortIRQClosure.CSRPortIRQClosure.masked _ _ L) in H.
 rewrite (CSRPortIRQClosure.CSRPortIRQClosure.masked _ _ L).
 unfold CSRPortIRQClosure.CSRPortIRQClosure.cut in *.
 by rewrite /norm dut_fit_uint_low (low_low _ (leqnn 64)) in H.
Qed.
Lemma holds d m:shape m (norm d) -> inter (norm d) m=norm d.
Proof.
 move=> Shape. have H:=retained _ _ Shape. by rewrite (CSRPortGuardShape.CSRPortGuardShape.stable _ _ Shape) in H.
Qed.
Lemma interrupt d p :
 shape irq_mask (norm d) -> shape irq_mask p ->
 retained_silent IRQ d /\ forall req,permitted IRQ d p (Software req).
Proof.
 move=> D P.
 have Hold:=raw _ _ irq_keep D Logic.eq_refl Logic.eq_refl.
 exact (conj (conj Hold (holds _ _ D)) (fun _=>conj Hold (outside _ _ P))).
Qed.
Lemma exception d p :
 shape exc_mask (norm d) -> shape exc_mask p ->
 retained_silent EXC d /\ forall req,permitted EXC d p (Software req).
Proof.
 move=> D P.
 have Hold:=raw _ _ exc_keep D Logic.eq_refl Logic.eq_refl.
 exact (conj (conj Hold (holds _ _ D)) (fun _=>conj Hold (outside _ _ P))).
Qed.
Print Assumptions interrupt.
Print Assumptions exception.
End CSRPortDelegationShape.
