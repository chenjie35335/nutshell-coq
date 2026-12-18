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
Module RFCSR.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module X := CSRPrefix.
Module M := CSRActual.
Module V := CSRVisible.
Definition output k := X.output (X.row k).
Definition sources k s d :=
 Store.acc 19671%num s=Store.acc 78886%num d /\
 CSRRead.enabled s (X.is32 (X.row k))=false /\
 V.coherent (M.ref_source k s) (M.dut_source (Store.acc 19671%num s) d).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma from_csr choices initial xs states prev past origin :
 logged choices initial xs states (prev::past) ->
 owner past = Some origin ->
 Store.acc 8279%num prev = from_nat 3 3 ->
 exists phase old sample final (v:edge_view choices phase old sample final),
 origin = lane_store v /\ low 64 (Store.acc 8425%num prev) = low 64 (Store.acc 8857%num origin).
Proof.
 move=> Log Owner Select.
 have Data := RFPaired.from_lane _ _ _ _ _ _ _ CsrLane Log Owner Select.
 have [ys [prior History]] := RFProduct.suffix _ _ _ _ _ Log [::prev] past Logic.eq_refl.
 clear Log. revert ys prior History Owner.
 induction past as [|s tail IH]; move=> ys prior History Owner; first discriminate.
 have [p [before [sample [v [Rest [Eq _]]]]]] := RFProduct.peel _ _ _ _ _ _ History.
 cbn [owner] in Owner.
 destruct (is_zero (Store.acc 8856%num s)); first exact (IH _ _ Rest Owner).
 have Same := Some_inj Owner. subst s.
 exists (F.Cycle (size p)), before, sample, prior, v. split; first exact (Logic.eq_sym Same).
 by rewrite Data -Same.
Qed.
Inductive accepts e s prev past : Prop :=
 | commit k origin :
   selected e s = Some (output k) -> wrote (index e) prev = true ->
   owner past = Some origin -> Store.acc 8279%num prev = from_nat 3 3 ->
   sources k s origin -> accepts e s prev past.
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [k origin Sel Hit Own Unit Inputs].
 have [p [old [i [st [d [Eq Wire]]]]]] := from_csr _ _ _ _ _ _ _ Log Own Unit.
 subst origin. rewrite ref_select Sel local_write Hit Wire.
 have [Addr [XL Bits]]:=Inputs.
 have Ref:=M.reference (RFStorage.snapshot v) k XL.
 have Dut:=M.dut (RFStorage.snapshot d).
 change (low 64 (Store.acc (output k) (lane_store v))=V.exposes (M.ref_source k (lane_store v))) in Ref.
 change (low 64 (Store.acc 8857%num (lane_store d))=V.exposes (M.dut_source (Store.acc 78886%num (lane_store d)) (lane_store d))) in Dut.
 rewrite Ref Dut -Addr. exact (V.aligned _ _ Bits).
Qed.
Print Assumptions from_csr.
Print Assumptions checked.
End RFCSR.
