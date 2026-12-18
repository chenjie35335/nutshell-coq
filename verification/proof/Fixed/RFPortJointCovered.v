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
From NutFixed Require Import RFPortJointDispatch RFPortJointWindow RFPortJointThree
 RFPortJointSelectedAddress RFPortJointCSR RFPortJointOldState RFPortJointWriteAtEX CSRPortPlainRead.
From NutFixed Require Import RFPortJointCSROwner RFPortJointUniform RFPortJointPlainRequest
 CSRPortStored CSRPortUniform.
From NutFixed Require Import RFPortJointAdditional RFPortJointVisible CSRPortAllPrior.
Module RFJointCovered.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
(* The residual branch is disjoint from all 34 checked CSR addresses.
   It records the unresolved GPR semantics of counters and other CSRs. *)
Definition residual e u w past :=
 (forall z,Store.acc 19671%num u<>RFJointAdditional.addr z) /\ RFJointVisible.remaining e u w past.
Definition csr:=RFJoint.union residual (RFJoint.union RFJointAdditional.known RFJointVisible.known).
Definition requests base loads effects:=RFJointOldState.guarded (RFJoint.union base (RFJoint.union loads csr)) effects.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCSROwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointDispatch.single choices inputs (requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointVisible.requests base loads effects).
Proof.
 move=> Run Owners All Ledger start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[[_ Csr]|[New|Old]]]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - by right;left.
 - by right;right;left.
 - right. right. left.
   have [k [z [Sel [Adr Bound]]]]:=New.
   split;first by move=> r; rewrite Adr;exact (RFJointAdditional.distinct z r).
   split;first by move=> p; rewrite Adr;exact (RFJointAdditional.different z p).
   have [Warm [Unit NZ]]:=RFJointCSROwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
     Run Owners Init Seq Log In Sel Fire.
   have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZ.
   have Source:=RFJointAdditional.source effects choices inputs result start xs states u w x older rest z
     Run All Init Seq Log Prior Warm Aligned Mode Adr Bound.
   exact (RFJointCSR.commit _ _ _ _ k x Sel Hit Own Unit Source).
 - by right;right;right.
Qed.
Print Assumptions reduce.
End RFJointCovered.
