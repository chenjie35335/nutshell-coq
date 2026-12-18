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
From NutFixed Require Import FixedCSRCommon FixedCSRReadResult CSRPortOpcode CSRPortData CSRPortALU CSRPortTransaction CSRPortPlainIdle.
From NutFixed Require Import CheckerSnapshot FixedCSRAllowed FixedCSRPermit FixedCSRPresence FixedCSRImplemented.
From NutFixed Require Import RFPortJointCatalog RFPortJointAccess RFPortJointRoster.
Module RFJointScope.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Import RFJointCatalog RFJointRoster.
(* Six reference write rows. The second and third alternatives retain
   the two shared counters and the reference-only addresses, respectively.
   An invalid operation cannot select a normal writeback row. *)
Definition remaining a := (a \in counters) \/ (a \in extra).
Theorem classify {choices phase states state te}
 (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) k e :
 let s:=C.current_values state in
 selected e s=Some (RFJointAccess.output k) ->
 FixedCSRAllowed.FixedCSRAllowed.invalid s k=false /\
 ((exists p,Store.acc 19671%num s=address p) \/ remaining (Store.acc 19671%num s)).
Proof.
 move=> s Hit. have [Legal Present]:=RFJointAccess.permissions snap k e Hit.
 split;first exact Legal.
 have [C|R]:=RFJointCatalog.partition _ Present.
 - left. exact (RFJointRoster.select _ C).
 - right. exact R.
Qed.
Print Assumptions classify.
End RFJointScope.
