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
Module CSRPortPhysicalEvidence.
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
Theorem unmasked r f :
 CSRPortStored.CSRPortStored.prior (CSRPortUniform.CSRPortUniform.row r) p1 (Some s0) s1 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 Store.acc 19671%num y=CSRPortUniform.CSRPortUniform.addr r ->
 CSRPortOldBank.CSRPortOldBank.prior x y f.
Proof.
 move=> Live Warm WB A.
 have L:=CSRPortStored.CSRPortStored.linked v w u (CSRPortUniform.CSRPortUniform.row r) Live Warm WB.
 have DX:=CSRPortUniform.CSRPortUniform.dut (PCPortRegisters.PCPortRegisters.snap v) r.
 have RY:=CSRPortUniform.CSRPortUniform.reference (PCPortRegisters.PCPortRegisters.snap u) r.
 have E:CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y) =
   FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
 { rewrite A. exact (Logic.eq_trans DX (Logic.eq_sym (Logic.eq_trans RY L))). }
 destruct f; try exact Logic.I; exact E.
Qed.
Theorem unmasked_dut r :
 Store.acc 78898%num x=CSRPortUniform.CSRPortUniform.addr r ->
 Store.acc 76944%num x=CSRPortData.CSRPortData.read x (register (CSRPortUniform.CSRPortUniform.row r)).
Proof.
 move=> Addr. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 unfold lane_store in Addr |- *.
 rewrite (CSRPortPlainRead.CSRPortPlainRead.actual Snap) /choice Addr.
 exact (CSRPortUniform.CSRPortUniform.dut Snap r).
Qed.
Theorem guarded r f :
 CSRPortStored.CSRPortStored.prior (CSRPortGuardMasks.CSRPortGuardMasks.row r) p1 (Some s0) s1 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 Store.acc 19671%num y=CSRPortGuardMasks.CSRPortGuardMasks.addr r ->
 nth false (CSRPortData.CSRPortData.read x (register (CSRPortGuardMasks.CSRPortGuardMasks.row r))) (CSRPortGuardMasks.CSRPortGuardMasks.bit r)=false ->
 CSRPortOldBank.CSRPortOldBank.prior x y f.
Proof.
 move=> Live Warm WB A Clear.
 have L:=CSRPortStored.CSRPortStored.linked v w u (CSRPortGuardMasks.CSRPortGuardMasks.row r) Live Warm WB.
 have DX:=CSRPortGuardMasks.CSRPortGuardMasks.dut (PCPortRegisters.PCPortRegisters.snap v) r.
 have RY:=CSRPortGuardMasks.CSRPortGuardMasks.reference (PCPortRegisters.PCPortRegisters.snap u) r.
 rewrite -L in Clear. specialize (RY Clear).
 have E:CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y) =
   FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
 { rewrite A. exact (Logic.eq_trans DX (Logic.eq_sym (Logic.eq_trans RY L))). }
 destruct f; try exact Logic.I; exact E.
Qed.
Theorem guarded_dut r :
 Store.acc 78898%num x=CSRPortGuardMasks.CSRPortGuardMasks.addr r ->
 Store.acc 76944%num x=CSRPortData.CSRPortData.read x (register (CSRPortGuardMasks.CSRPortGuardMasks.row r)).
Proof.
 move=> Addr. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 unfold lane_store in Addr |- *.
 rewrite (CSRPortPlainRead.CSRPortPlainRead.actual Snap) /choice Addr.
 exact (CSRPortGuardMasks.CSRPortGuardMasks.dut Snap r).
Qed.
End Pair.
Print Assumptions unmasked.
Print Assumptions guarded.
End CSRPortPhysicalEvidence.
