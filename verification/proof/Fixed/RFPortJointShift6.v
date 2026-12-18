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
From NutFixed Require Import RFPortJoint RFPortPaired RFPortShiftRef RFPortShiftDUT RFPortIMC.
From NutFixed Require Import RFPortShift.
From NutProof Require Import SignedShift64Facts.
Module RFJointShift6.
Import RFShift.
Definition inputs k (s d:Store.t) :=
 Store.acc (left k) s = Store.acc 76117%num d /\
 low 6 (Store.acc (right k) s) = low 6 (Store.acc 76116%num d).
Definition accepts :=RFPaired.accepts output tag inputs.
Theorem checked:RFJoint.proved accepts.
Proof.
 apply (RFPaired.checked output tag inputs).
 move=> choices p0 old0 inp0 s0 p1 old1 inp1 s1 d r k Code [X Y].
 destruct k; cbn [output left right tag] in X,Y,Code |- *.
 - rewrite (ReferenceSLLActualArithmetic.actual_value r) (DUTSLL64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceSLLActualArithmetic.calculate. by rewrite Y.
 - rewrite (ReferenceSLLIActualArithmetic.actual_value r) (DUTSLL64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceSLLIActualArithmetic.calculate, ReferenceSLLActualArithmetic.calculate. by rewrite Y.
 - rewrite (ReferenceCSLLIActualArithmetic.actual_value r) (DUTSLL64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceCSLLIActualArithmetic.calculate, ReferenceSLLActualArithmetic.calculate. by rewrite Y.
 - rewrite (ReferenceSRLActualArithmetic.actual_value r) (DUTSRL64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceSRLActualArithmetic.calculate. by rewrite Y.
 - rewrite (ReferenceSRLIActualArithmetic.actual_value r) (DUTSRL64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceSRLIActualArithmetic.calculate, ReferenceSRLActualArithmetic.calculate. by rewrite Y.
 - rewrite (ReferenceCSRLIActualArithmetic.actual_value r) (DUTSRL64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceCSRLIActualArithmetic.calculate, ReferenceSRLActualArithmetic.calculate. by rewrite Y.
 - rewrite (ReferenceSRAActualArithmetic.actual_value r) (DUTSRA64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceSRAActualArithmetic.calculate, SignedShift64Facts.SignedShift64Facts.calculate, SignedShift64Facts.SignedShift64Facts.native. by rewrite Y.
 - rewrite (ReferenceSRAIActualArithmetic.actual_value r) (DUTSRA64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceSRAIActualArithmetic.calculate, ReferenceSRAActualArithmetic.calculate, SignedShift64Facts.SignedShift64Facts.calculate, SignedShift64Facts.SignedShift64Facts.native. by rewrite Y.
 - rewrite (ReferenceCSRAIActualArithmetic.actual_value r) (DUTSRA64Output.selected_output d Code) X -!P.fit_uint_low P.fit_idempotent.
   unfold ReferenceCSRAIActualArithmetic.calculate, ReferenceSRAActualArithmetic.calculate, SignedShift64Facts.SignedShift64Facts.calculate, SignedShift64Facts.SignedShift64Facts.native. by rewrite Y.
Qed.
Print Assumptions checked.
End RFJointShift6.
