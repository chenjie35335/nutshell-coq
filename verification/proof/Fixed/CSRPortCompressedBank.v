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
From NutFixed Require Import CSRPortOldBank CSRPortCompressedRead.
Module CSRPortCompressedBank.
Import CSRPortOldBank.CSRPortOldBank.
Import CheckerRows.CheckerRows RFPortCSRBinding.CSRBinding FixedCSRReadPorts.FixedCSRReadPorts
 CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Read.
Context {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2).
Local Notation x := (C.current_values st0).
Local Notation y := (C.current_values st2).
Lemma read k :
 Store.acc 78898%num x=Store.acc 19671%num y ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 Store.acc 19671%num y \in FixedCSRPresence.FixedCSRPresence.keys ->
 extract 2 2 (Store.acc 20533%num y)=[::true] ->
 old x (Store.acc 19671%num y)=FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y) ->
 Store.acc 76944%num x = Store.acc (result k) y.
Proof.
 move=> Same Mode Inc Other Prev.
 have I:FixedCSRReadResult.FixedCSRReadResult.implemented (Store.acc 19671%num y).
 { exact (member _ _ Inc). }
 rewrite (CSRPortCompressedRead.CSRPortCompressedRead.actual u k Mode I Other) -Prev.
 rewrite (CSRPortPlainRead.CSRPortPlainRead.actual v) /choice Same. reflexivity.
Qed.
End Read.
Print Assumptions read.
End CSRPortCompressedBank.
