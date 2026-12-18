From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutUpdated Require Import RFPortCSR64.
Module RFCSRReadback.
Import RFCSR64.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module
 G.old G.mask X.row H.implemented H.keys CSRBinding.entries.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
(* Before the final RF alias, the same read can be used by set/clear. *)
Theorem reference k : CSRXLen.rv64 s ->
 Store.acc (X.slice (X.row k)) s=V.exposes (old_state k s).
Proof.
 move=> Mode.
 have [/andP [D1 /andP [D2 _]] _]:=andP (X.checked k).
 have [W Slice]:=X.clip64 snap _ _ D2.
 have [_ Alias]:=X.alias snap _ _ D1 W.
 have [N Wide]:=CSRXLen.actual snap k Mode.
 have [Cal Mask]:=I.actual snap k.
 have Value:=M.reference snap k N.
 rewrite Alias Slice !X.trim /M.ref_source Wide /X.special_active (H.special snap k) Cal Mask (H.present snap k) in Value.
 rewrite Slice. exact Value.
Qed.
End Runtime.
Print Assumptions reference.
End RFCSRReadback.
