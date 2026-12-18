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
From NutFixed Require Import RFPortJointCSRDUT RFPortJointCSRRead RFPortJointCSRPrefix RFPortJointCSR FixedCSRXLen
 CSRPortPlainRead CSRPortAnchors CSRPortReadSources FixedCSRReadResult FixedCSRPlain FixedCSRStateFrame FixedCSRWriterBindings
 FixedCSRPrefixWires ForwardNodes CSRPortData.
Module RFJointPlain.
Import CSRPortPlainRead.CSRPortPlainRead CSRPortAnchors.CSRPortAnchors CSRPortReadSources.CSRPortReadSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Lemma reference {choices phase states st te} (snap:S.snapshot choices phase states st te) r :
 let s:=C.current_values st in
 Store.acc 19671%num s=from_nat 12 (number r) ->
 RFJointCSRRead.from_bank s=CSRVisible.Src 64 (low 64 (Store.acc (spec r) s)) (ones 64).
Proof.
 cbn zeta. move=> Adr.
 rewrite /RFJointCSRRead.from_bank /RFJointCSRPrefix.special Adr -(address r)
   FixedCSRPlain.FixedCSRPlain.ordinary.
 cbn [andb].
 rewrite /FixedCSRReadResult.FixedCSRReadResult.old FixedCSRPlain.FixedCSRPlain.raw_field
   FixedCSRPlain.FixedCSRPlain.mask.
 change (CSRVisible.Src 64 (low 64 (low 64 (Store.acc (FixedCSRWriterBindings.FixedCSRWriterBindings.old (slot r)) (C.current_values st)))) (ones 64)=CSRVisible.Src 64 (low 64 (Store.acc (spec r) (C.current_values st))) (ones 64)).
 by rewrite (FixedCSRStateFrame.FixedCSRStateFrame.current snap (slot r)) !FixedCSRPrefixWires.FixedCSRPrefixWires.twice reg_id.
Qed.
Lemma dut {choices phase states st te} (snap:S.snapshot choices phase states st te) r :
 let s:=C.current_values st in
 RFJointCSRDUT.dut_source (from_nat 12 (number r)) s=CSRVisible.Src 64 (Store.acc (register r) s) (ones 64).
Proof.
 cbn zeta. have [_ H]:=ForwardNodes.CSRRead.read snap _ _ (masks r) Logic.eq_refl.
 change (Store.acc (mask r) (C.current_values st)=ones 64) in H.
 unfold RFJointCSRDUT.dut_source. fold (picked r).
 have Spec:=located r. case Eq:(picked r)=>[row|] in Spec |- *;last contradiction.
 case:Spec=>[PW [RW [Raw Mask]]].
 rewrite /CSRDUT.source /CSRDUT.visible PW RW Raw Mask.
 cbn [CSRDUT.mw ForwardNodes.CSRRead.field_val]. by rewrite H subnn !zext0.
Qed.
Lemma full a b : low 64 a=low 64 b ->
 CSRVisible.coherent (CSRVisible.Src 64 (low 64 a) (ones 64)) (CSRVisible.Src 64 b (ones 64)).
Proof.
 move=> Eq i LT. rewrite /CSRVisible.shown /CSRVisible.bit. cbn [CSRVisible.span CSRVisible.old CSRVisible.mask].
 rewrite Eq (MstatusBitProjection.MstatusBitProjection.nth_low_inside _ _ _ LT).
 split; first by move=> _ _. split; by move=> A B; rewrite A in B.
Qed.
Theorem source {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) (u:edge_view choices p2 s1 i2 s2) r :
 CSRPortAnchors.CSRPortAnchors.prior p1 s0 s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 Store.acc 19671%num (lane_store u)=from_nat 12 (number r) ->
 Store.acc 78898%num (lane_store v)=from_nat 12 (number r) ->
 FixedCSRXLen.FixedCSRXLen.rv64 (lane_store u) ->
 RFJointCSR.sources (lane_store u) (lane_store v).
Proof.
 move=> Prior Eval Adr Addr Mode. split;first exact (Logic.eq_trans Adr (Logic.eq_sym Addr)).
 split;first exact Mode. split.
 - rewrite Adr -(address r). exact (FixedCSRPlain.FixedCSRPlain.included (slot r)).
 - have Anchor:=linked v w u Prior Eval r.
   rewrite /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm
    !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Anchor.
   have Ref:=reference (RFStorage.snapshot u) r Adr. have Dut:=dut (RFStorage.snapshot v) r.
   unfold lane_store in *. rewrite Ref Adr Dut. exact (full _ _ Anchor).
Qed.
Print Assumptions source.
End RFJointPlain.
