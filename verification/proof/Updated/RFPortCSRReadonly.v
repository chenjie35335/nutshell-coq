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
From NutUpdated Require Import RFPortCSRIds RFPortCSRIdentity.
Module RFCSRReadonly.
Import RFCSRIdentity.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs R.eval_module.
Lemma recorded choices initial xs states store past :
 RFCSRIds.before initial ->
 logged choices initial xs states (store::past) ->
 zero store /\ exists phase st te, S.snapshot choices phase states st te /\ C.current_values st=store.
Proof.
 move=> Init Log.
 have [p [pre [i [w [Tail [Eq Snap]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 split.
 - rewrite Eq. exact (RFCSRIds.current w (RFCSRIds.history _ _ _ _ _ Tail Init)).
 - exists (F.Cycle (size p)). exact Snap.
Qed.
Theorem readable choices initial xs states s prev origin rest k i :
 RFCSRIds.before initial ->
 logged choices initial xs states (s::prev::origin::rest) ->
 Store.acc 19671%num s=address i ->
 CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) origin).
Proof.
 move=> Init Log Addr.
 have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Log [::s;prev] (origin::rest) Logic.eq_refl.
 have [D _]:=recorded _ _ _ _ _ _ Init Earlier.
 have [R0 [ph [st [te [Snap Eq]]]]]:=recorded _ _ _ _ _ _ Init Log.
 subst s. exact (coherent Snap k i origin R0 D Addr).
Qed.
Print Assumptions readable.
End RFCSRReadonly.
