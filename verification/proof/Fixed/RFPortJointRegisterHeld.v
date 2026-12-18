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
From NutFixed Require Import CSRPortIssueRegisters CSRPortIssueCapture.
Module RFJointRegisterHeld.
Lemma path:chain S.table S.base CheckerWiring.regs 7 76045%num 8366%num [::23535].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition held s:=is_zero (Store.acc 8924%num s)=true.
Lemma adjacent choices start xs states x y past:
 logged choices start xs states (x::y::past) -> held y ->
 Store.acc 76045%num y=Store.acc 76045%num x.
Proof.
 move=> Log Idle.
 have [p [s0 [j [w [Mid [W [sw [tw [Now WW]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [i [v [Old [X [sv [tv [Prev XX]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have A:=path_value Now _ _ _ _ path. have B:=path_value Prev _ _ _ _ path.
 rewrite WW in A. rewrite XX in B.
 subst x y.
 have Hold:=proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v w) Idle
   CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 change (Store.acc 8366%num (lane_store w)=Store.acc 8366%num (lane_store v)) in Hold.
 by rewrite B A Hold.
Qed.
Theorem launch choices start x newer a tail:
 forall xs states past, logged choices start xs states (x::past) ->
 x::past=newer++a::tail ->
 List.Forall held (behead (newer++[::a])) ->
 Store.acc 76045%num a=Store.acc 76045%num x.
Proof.
 revert x. induction newer as [|h newer IH];move=> x xs states past Log Split Quiet.
 - have E:=f_equal (head x) Split. change (x=a) in E. by rewrite E.
 - have P:=f_equal (@behead Store.t) Split. change (past=newer++a::tail) in P.
   change (List.Forall held (newer++[::a])) in Quiet.
   have [p [s0 [j [w [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   clear Split. subst past. case:newer IH Quiet Log Mid=> [|b z] IH Quiet Log Mid.
   + exact (adjacent _ _ _ _ _ _ _ Log (List.Forall_inv Quiet)).
   + have Eq:=adjacent _ _ _ _ _ _ _ Log (List.Forall_inv Quiet).
     exact (Logic.eq_trans (IH b _ _ _ Mid Logic.eq_refl (List.Forall_inv_tail Quiet)) Eq).
Qed.
Print Assumptions launch.
End RFJointRegisterHeld.
