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
From NutFixed Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutFixed Require Import RFPortLogical.
From NutFixed Require CSRPortIssueRegisters CSRPortIssueCapture.
From NutFixed Require Import DUTIssuePCContract RFPortCSRHistory.
Module RFJointPCEX.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma history choices initial past issue :
 RFCSRIssue.issued past=Some issue ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 Store.acc 7676%num (lane_store v)=C.fit (Fuint 39) (Store.acc 8977%num issue).
Proof.
 induction past as [|s ss IH];first discriminate.
 cbn [RFCSRIssue.issued].
 case Pulse:(is_zero (Store.acc 8924%num s))=> Eq xs states phase sample final v Log;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;subst s.
 - by rewrite (DUTIssuePCContract.DUTIssuePCContract.issue_pc_hold_two_views _ _ _ _ _ _ _ _ w v Pulse)
      (IH Eq _ _ _ _ _ w Tail) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - have E:=Some_inj Eq. subst issue.
   exact (DUTIssuePCContract.DUTIssuePCContract.issue_pc_two_views _ _ _ _ _ _ _ _ w v Pulse).
Qed.
Print Assumptions history.
End RFJointPCEX.
