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
From NutFixed Require Import RFPortCSRDUT RFPortCSRBinding RFPortCSRVisible.
From NutProof Require MstatusBitProjection.
From NutFixed Require Import RFPortJointProjection RFPortJointCSR RFPortJointCSRPrefix RFPortCSRIALign
 FixedCSRReadResult FixedCSRXLen FixedCSRImplemented CSRPortOldBank CSRPortData
 CSRPortPhysical CSRPortStored CSRPortIRQPorts CSRPortIRQFields CSRPortGuardMasks
 CSRPortViews CSRPortPhysicalEvidence CSRPortViewEvidence CSRPortIRQExposure CSRPortOpcode.
Module RFJointEight.
Inductive port :=
 | View (r:CSRPortViews.CSRPortViews.port)
 | Trap (r:CSRPortGuardMasks.CSRPortGuardMasks.port)
 | IRQ (r:CSRPortIRQFields.CSRPortIRQFields.port).
Definition addr k:=match k with
 | View r=>CSRPortViews.CSRPortViews.addr r
 | Trap r=>CSRPortGuardMasks.CSRPortGuardMasks.addr r
 | IRQ r=>CSRPortIRQFields.CSRPortIRQFields.addr r end.
Definition row k:=match k with
 | View r=>CSRPortViews.CSRPortViews.row r
 | Trap r=>CSRPortGuardMasks.CSRPortGuardMasks.row r
 | IRQ r=>CSRPortIRQFields.CSRPortIRQFields.row r end.
Definition prior_value k x:=CSRPortData.CSRPortData.read x (CSRPortPhysical.CSRPortPhysical.register (row k)).
Definition condition k x:=match k with
 | View _=>True
 | Trap r=>nth false (prior_value k x) (CSRPortGuardMasks.CSRPortGuardMasks.bit r)=false
 | IRQ CSRPortIRQFields.CSRPortIRQFields.ISA=>True
 | IRQ r=>CSRPortIRQFields.CSRPortIRQFields.shape r (prior_value k x)
 end.
Lemma included k : FixedCSRReadResult.FixedCSRReadResult.implemented (addr k).
Proof.
 unfold FixedCSRReadResult.FixedCSRReadResult.implemented.
 have Hit: (addr k \in map FixedCSRImplemented.FixedCSRImplemented.key
  (FixedCSRImplemented.FixedCSRImplemented.rows FixedCSRImplemented.FixedCSRImplemented.GateRW))
  by destruct k as [[]|[]|[]];vm_compute;reflexivity.
 move:Hit. generalize (map FixedCSRImplemented.FixedCSRImplemented.key
  (FixedCSRImplemented.FixedCSRImplemented.rows FixedCSRImplemented.FixedCSRImplemented.GateRW)).
 elim=> [|v vs IH] //=. rewrite inE. move/orP=> [/eqP ->|Q]; [by left|right; exact (IH Q)].
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Section Edge.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem source k :
 CSRPortStored.CSRPortStored.prior (row k) p1 (Some s0) s1 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 Store.acc 19671%num y=addr k ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 20533%num y=CSRPortIRQPorts.CSRPortIRQPorts.misa_reset ->
 condition k x -> RFJointCSR.sources y x.
Proof.
 move=> Live Warm WB A Address Hist Extra.
 apply RFJointProjection.source.
 - exact (Logic.eq_sym Address).
 - by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 Hist.
 - rewrite A. exact (included k).
 - rewrite /RFJointCSRPrefix.special /CSRIALign.compressed Hist. by case:(_ == _).
 (* The RS instance extracts the old-bank equation of the existing
    physical read theorem. There is no operation premise on that theorem. *)
 change (CSRPortOldBank.CSRPortOldBank.prior x y CSRPortOpcode.CSRPortOpcode.RS).
 destruct k as [r|r|r].
 - exact (CSRPortViewEvidence.CSRPortViewEvidence.projected v w u r CSRPortOpcode.CSRPortOpcode.RS Live Warm WB A).
 - exact (CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.guarded v w u r CSRPortOpcode.CSRPortOpcode.RS Live Warm WB A Extra).
 - have L:=CSRPortStored.CSRPortStored.linked v w u (CSRPortIRQFields.CSRPortIRQFields.row r) Live Warm WB.
   have Good:CSRPortIRQFields.CSRPortIRQFields.shape r (prior_value (IRQ r) x).
   { destruct r;try exact Extra.
     have Y:=CSRPortPhysical.CSRPortPhysical.current (RFStorage.snapshot u) CSRPortPhysical.CSRPortPhysical.RMisa.
     exact (Logic.eq_trans (Logic.eq_sym L) (Logic.eq_trans (Logic.eq_sym Y) Hist)). }
   have DX:=CSRPortIRQExposure.CSRPortIRQExposure.dut (RFStorage.snapshot v) r.
   have RY:=CSRPortIRQFields.CSRPortIRQFields.reference (RFStorage.snapshot u) r.
   change (CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y)=
     FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y)).
   rewrite A. unfold lane_store in L,Good. rewrite L in RY.
   unfold prior_value in Good. cbn [row] in Good.
   rewrite (CSRPortIRQFields.CSRPortIRQFields.agrees r _ Good) in DX.
   exact (Logic.eq_trans DX (Logic.eq_sym RY)).
Qed.
End Edge.
Print Assumptions source.
End RFJointEight.
