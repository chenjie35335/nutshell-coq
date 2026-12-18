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
From NutFixed Require Import RFPortStorage.
From NutFixed Require Import RFPortJoint.
From NutFixed Require Import RFPortCurrentBank CSRPortLog CSRPortRS1Bank.
Module CSRPortRS1Prior.
Import ReferenceLayout CSRPortRS1Bank.CSRPortRS1Bank.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module lanes.
Definition earlier accept (stores:seq Store.t) :=
 forall e, List.In e lanes -> RFJoint.controls accept e (behead stores).
Definition values stores i := RFJoint.before i (behead stores).
Theorem prior accept (Valid:RFJoint.proved accept) choices initial input xs states st stores :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true = Some initial ->
 RFTrace.history choices initial xs states st ->
 logged choices initial xs states stores ->
 earlier accept stores ->
 bank (values stores) (C.current_values st).
Proof.
 move=> Init Hist Log Controls e Member.
 have [other [Log' Old]]:=RFCurrentBank.current accept Valid e choices initial input xs states st Member Init Hist.
 have Eq:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log' Log. subst other.
 exact (Old (Controls e Member)).
Qed.
Theorem operand accept (Valid:RFJoint.proved accept) choices initial input xs states st stores
 phase te (snap:S.snapshot choices phase states st te) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true = Some initial ->
 RFTrace.history choices initial xs states st ->
 logged choices initial xs states stores ->
 earlier accept stores ->
 Store.acc 11599%num (C.current_values st) = zeros 64 ->
 size (Store.acc 26367%num (C.current_values st)) = 5 ->
 Store.acc 30773%num (C.current_values st) =
 CSRPortRS1Bank.CSRPortRS1Bank.select (values stores) (Store.acc 26367%num (C.current_values st)).
Proof.
 move=> Init Hist Log Controls.
 exact (indexed snap (values stores) (prior _ Valid _ _ _ _ _ _ _ Init Hist Log Controls)).
Qed.
Print Assumptions operand.
End CSRPortRS1Prior.
