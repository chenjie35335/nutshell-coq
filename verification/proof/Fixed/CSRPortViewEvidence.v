From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require RFPortCSRBinding ForwardNodes.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import FixedCSRReadResult FixedCSRReadPorts FixedCSRPrefixWires FixedCSRPresence
 FixedCSRXLen CSRPortPlainRead CSRPortOpcode.
From NutFixed Require Import CSRPortPhysical CSRPortStored CSRPortUniform CSRPortGuardMasks CSRPortOldBank.
From NutFixed Require Import CSRPortViews.
Module CSRPortViewEvidence.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFPortCSRBinding.CSRBinding
 CSRPortOpcode.CSRPortOpcode CSRPortPhysical.CSRPortPhysical.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Pair.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem projected r f :
 CSRPortStored.CSRPortStored.prior (CSRPortViews.CSRPortViews.row r) p1 (Some s0) s1 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 Store.acc 19671%num y=CSRPortViews.CSRPortViews.addr r ->
 CSRPortOldBank.CSRPortOldBank.prior x y f.
Proof.
 move=> Live Warm WB A.
 have L:=CSRPortStored.CSRPortStored.linked v w u (CSRPortViews.CSRPortViews.row r) Live Warm WB.
 have DX:=CSRPortViews.CSRPortViews.dut (PCPortRegisters.PCPortRegisters.snap v) r.
 have RY:=CSRPortViews.CSRPortViews.reference (PCPortRegisters.PCPortRegisters.snap u) r.
 have E:CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y) =
   FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
 { rewrite A. rewrite L in RY. exact (Logic.eq_trans DX (Logic.eq_sym RY)). }
 destruct f; try exact Logic.I; exact E.
Qed.
End Pair.
Print Assumptions projected.
End CSRPortViewEvidence.
