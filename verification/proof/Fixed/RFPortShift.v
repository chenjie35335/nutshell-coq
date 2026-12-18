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
Module RFShift.
Inductive kind := SLL | SLLI | CSLLI | SRL | SRLI | CSRLI | SRA | SRAI | CSRAI.
Definition output (k:kind) : VarOrder.T := match k with
 | SLL => 60845%num
 | SLLI => 61422%num
 | CSLLI => 55517%num
 | SRL => 60372%num
 | SRLI => 61309%num
 | CSRLI => 55366%num
 | SRA => 60252%num
 | SRAI => 61194%num
 | CSRAI => 55211%num
 end.
Definition left (k:kind) : VarOrder.T := match k with
 | SLL => 30773%num
 | SLLI => 30773%num
 | CSLLI => 52566%num
 | SRL => 30773%num
 | SRLI => 30773%num
 | CSRLI => 55369%num
 | SRA => 30773%num
 | SRAI => 30773%num
 | CSRAI => 55216%num
 end.
Definition right (k:kind) : VarOrder.T := match k with
 | SLL => 50550%num
 | SLLI => 52564%num
 | CSLLI => 52564%num
 | SRL => 50550%num
 | SRLI => 52564%num
 | CSRLI => 52564%num
 | SRA => 50550%num
 | SRAI => 52564%num
 | CSRAI => 52564%num
 end.
Definition tag (k:kind) : nat := match k with
 | SLL => 1
 | SLLI => 1
 | CSLLI => 1
 | SRL => 5
 | SRLI => 5
 | CSRLI => 5
 | SRA => 13
 | SRAI => 13
 | CSRAI => 13
 end.

Definition operands k (s d:Store.t) :=
 Store.acc (left k) s = Store.acc 76117%num d /\ Store.acc (right k) s = Store.acc 76116%num d.
Definition accepts := RFPaired.accepts output tag operands.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply (RFPaired.checked output tag operands).
 move=> choices p0 old0 inp0 s0 p1 old1 inp1 s1 d r k Code [X Y].
 destruct k; cbn [output left right tag] in X,Y,Code |- *.
 - rewrite (ReferenceSLLActualArithmetic.actual_value r) (DUTSLL64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceSLLIActualArithmetic.actual_value r) (DUTSLL64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceCSLLIActualArithmetic.actual_value r) (DUTSLL64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceSRLActualArithmetic.actual_value r) (DUTSRL64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceSRLIActualArithmetic.actual_value r) (DUTSRL64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceCSRLIActualArithmetic.actual_value r) (DUTSRL64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceSRAActualArithmetic.actual_value r) (DUTSRA64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceSRAIActualArithmetic.actual_value r) (DUTSRA64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
 - rewrite (ReferenceCSRAIActualArithmetic.actual_value r) (DUTSRA64Output.selected_output d Code) X Y -!P.fit_uint_low P.fit_idempotent. reflexivity.
Qed.

Definition rules := RFJoint.union RFJoint.arithmetic accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFJoint.arithmetic_proved checked). Qed.
Definition supported choices samples result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices samples result.
Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 supported choices samples result ->
 RFIMC.nonzero_gprs choices samples result.
Proof. exact (RFJointAssertions.all_registers rules verified choices samples result). Qed.
End RFShift.
Print Assumptions RFShift.generated_nonzero_gprs.
