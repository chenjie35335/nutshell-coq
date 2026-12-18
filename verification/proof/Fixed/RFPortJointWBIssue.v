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
From NutFixed Require Import RFPortCSRHistory RFPortJointWBIssueCapture RFPortJointWBIssueRegisters.
Module RFJointWBIssue.
Import RFCSRIssue RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.
Module W:=RFPortJointWBIssueCapture.RFPortJointWBIssueCapture.
Definition incoming b:=match b with Enable=>8497%num|Destination=>8496%num|_=>source b end.
Definition sent b s:=C.fit (Fuint (width b)) (Store.acc (incoming b) s).
Lemma en:chain S.table S.base regs 1 8933%num 8497%num [::16879].
Proof. vm_compute;reflexivity. Qed.
Lemma rd:chain S.table S.base regs 5 8932%num 8496%num [::16880].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma actual {choices phase states st te} (snap:S.snapshot choices phase states st te) b:
 W.fresh b (C.current_values st)=sent b (C.current_values st).
Proof.
 destruct b;try reflexivity.
 - change (C.fit (Fuint 1) (Store.acc 8933%num (C.current_values st))=C.fit (Fuint 1) (Store.acc 8497%num (C.current_values st))). rewrite (path_value snap _ _ _ _ en). exact (T.fit_idempotent _ _).
 - change (C.fit (Fuint 5) (Store.acc 8932%num (C.current_values st))=C.fit (Fuint 5) (Store.acc 8496%num (C.current_values st))). rewrite (path_value snap _ _ _ _ rd). exact (T.fit_idempotent _ _).
Qed.
Lemma history choices initial past origin :
 issued past=Some origin ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 forall b, W.held b (lane_store v)=sent b origin.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [issued]. case E:(is_zero (Store.acc 8924%num s)); move=> Q xs states phase sample final v Log b;
 have [p [pre [i [w [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 subst s; have [Hold Accept]:=W.locked w v.
 - rewrite (Hold E b). exact (IH Q _ _ _ _ _ w Tail b).
 - have Same:=Some_inj Q. subst origin. rewrite (Accept E b). exact (actual (RFStorage.snapshot w) b).
Qed.
Print Assumptions history.
End RFJointWBIssue.
