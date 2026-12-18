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
From NutFixed Require Import RFPortCSRVisible RFPortJointCSRDUT RFPortJointCSRRead FixedCSRReadResult FixedCSRXLen.
Module RFJointCSR.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module X:=FixedCSRReadResult.FixedCSRReadResult.
Module B:=RFJointCSRRead.
Module M:=RFJointCSRDUT.
Module V:=CSRVisible.
Definition output:=X.gpr.
Definition sources s d :=
 Store.acc 19671%num s=Store.acc 78898%num d /\
 FixedCSRXLen.FixedCSRXLen.rv64 s /\
 X.implemented (Store.acc 19671%num s) /\
 V.coherent (B.from_bank s) (M.dut_source (Store.acc 19671%num s) d).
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
   sources s origin -> accepts e s prev past.
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [k origin Sel Hit Own Unit Inputs].
 have [p [old [i [st [d [Eq Wire]]]]]] := from_csr _ _ _ _ _ _ _ Log Own Unit.
 subst origin. rewrite ref_select Sel local_write Hit Wire.
 have [Addr [XL [Inc Bits]]]:=Inputs.
 have Ref:=B.readback (RFStorage.snapshot v) k XL Inc.
 have Dut:=M.dut (RFStorage.snapshot d).
 change (low 64 (Store.acc (output k) (lane_store v))=V.exposes (B.from_bank (lane_store v))) in Ref.
 change (low 64 (Store.acc 8857%num (lane_store d))=V.exposes (M.dut_source (Store.acc 78898%num (lane_store d)) (lane_store d))) in Dut.
 rewrite Ref Dut -Addr. exact (V.aligned _ _ Bits).
Qed.
Print Assumptions from_csr.
Print Assumptions checked.
End RFJointCSR.
