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
Module RFCSRIssue.
Module G := CSRPortIssueRegisters.CSRPortIssueRegisters.
Module L := CSRPortIssueCapture.CSRPortIssueCapture.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Newest sample first. A stall can retain a packet for an arbitrary number
   of samples. The witness must be an actual issue pulse in this prefix. *)
Fixpoint issued (xs:seq Store.t) :=
 if xs is s::ss then if is_zero (Store.acc 8924%num s) then issued ss else Some s
 else None.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma history choices initial past origin :
 issued past=Some origin ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 forall b, L.held b (lane_store v)=L.fresh b origin.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [issued]. case E:(is_zero (Store.acc 8924%num s)); move=> Q xs states phase sample final v Log b;
 have [p [pre [i [w [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 subst s; have [Hold Accept]:=L.locked w v.
 - rewrite (Hold E b). exact (IH Q _ _ _ _ _ w Tail b).
 - have Same:=Some_inj Q. subst origin. exact (Accept E b).
Qed.
Print Assumptions history.
End RFCSRIssue.
