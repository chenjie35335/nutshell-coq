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
From NutFixed Require Import RFPortCSRDUT RFPortCSRBinding RFPortCSRVisible.
Module RFJointCSRDUT.
Module D:=CSRDUT.
Module V:=CSRVisible.
Module A:=CSRBinding.
Definition dut_source addr s :=
 if D.lookup addr A.entries is Some r then V.Src (D.pw r) (D.source s r) (D.visible s r)
 else V.empty.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.pending C.type_env regs A.entries.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem dut :
 low 64 (Store.acc 8857%num s)=V.exposes (dut_source (Store.acc 78898%num s) s).
Proof.
 rewrite (A.actual snap) /A.choice /dut_source.
 case:(D.lookup _ _)=> [r|]; last reflexivity.
 change (D.projection s r=low 64 (D.portion s r)).
 have Le:size(D.portion s r)<=64 by rewrite /D.portion size_low /D.pw; case: (_ == _).
 by rewrite (low_oversize Le) /D.projection /zext /D.portion size_low.
Qed.
End Runtime.
Print Assumptions dut.
End RFJointCSRDUT.
