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
Module RFCSR64.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module X := CSRPrefix.
Module M := CSRActual.
Module V := CSRVisible.
Module B := CSRBank.
Module G := CSRColumns.
Module I := CSRIALign.
Module H := CSRHas.
Definition old_state k s :=
 let addr := Store.acc 19671%num s in
 if (addr==from_nat 12 833) && ~~I.compressed s
 then V.Src 64 (low 64 (Store.acc 20529%num s)) I.epc_bits
 else if H.implemented addr then V.Src 64
  (B.pick s (B.lookup addr (G.old k))) (B.pick s (B.lookup addr (G.mask k)))
 else V.empty.
Definition sources k s d :=
 Store.acc 19671%num s=Store.acc 78886%num d /\
 CSRXLen.rv64 s /\
 V.coherent (old_state k s) (M.dut_source (Store.acc 19671%num s) d).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module
 G.old G.mask X.row H.implemented H.keys CSRBinding.entries.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem from_state k d : sources k s d -> RFCSR.sources k s d.
Proof.
 move=> [A [Mode Align]]. have [N W]:=CSRXLen.actual snap k Mode.
 have [Cal Mask]:=I.actual snap k.
 split; first exact A. split; first exact N.
 rewrite /M.ref_source W /X.special_active (H.special snap k) Cal Mask (H.present snap k).
 exact Align.
Qed.
End Runtime.
Inductive accepts e s prev past : Prop :=
 | commit k origin :
   selected e s = Some (RFCSR.output k) -> wrote (index e) prev = true ->
   owner past = Some origin -> Store.acc 8279%num prev = from_nat 3 3 ->
   sources k s origin -> accepts e s prev past.
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [k origin Sel Hit Own Unit Inputs].
 apply (RFCSR.checked _ _ _ _ _ _ _ _ _ _ v Log).
 exact (RFCSR.commit _ _ _ _ k origin Sel Hit Own Unit (from_state (RFStorage.snapshot v) _ _ Inputs)).
Qed.
Print Assumptions from_state.
Print Assumptions checked.
End RFCSR64.
