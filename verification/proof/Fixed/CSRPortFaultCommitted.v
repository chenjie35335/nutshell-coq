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

From NutFixed Require Import EventPortSignals EventPortDelay.
From NutFixed Require Import CSRPortFetchPage CSRPortOpcode CSRPortTransaction CSRPortFaultDecision FixedCSRSelect FixedCSRAllowed CSRPortPlainAccess.
Module CSRPortFaultCommitted.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortOpcode.CSRPortOpcode
 CSRPortDecode.CSRPortDecode CSRPortTransaction.CSRPortTransaction CSRPortPlainAccess.CSRPortPlainAccess.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Theorem regular {choices phase states st te} (snap:S.snapshot choices phase states st te) f :
 let y:=C.current_values st in
 fetched f y -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false ->
 active y 19315%num=false.
Proof.
 move=> y [Live Code] Good.
 have Sel:FixedCSRSelect.FixedCSRSelect.active y (mapped f)=true.
 { unfold FixedCSRSelect.FixedCSRSelect.active.
   have E:FixedCSRSelect.FixedCSRSelect.literal32 (mapped f)=literal32 f by destruct f.
   rewrite E. change ((literal32 f==opcode (Store.acc 19145%num y))=true).
   by rewrite Code eqxx. }
 have NotNop:Store.acc 19145%num y<>from_nat 32 19.
 { move=> Nop. rewrite Nop in Code. destruct f;vm_compute in Code;discriminate. }
 exact (CSRPortFaultDecision.CSRPortFaultDecision.ordinary snap _ Sel Good Live
  (CSRPortFetchPage.CSRPortFetchPage.ordinary snap Live NotNop)).
Qed.
Print Assumptions regular.
End CSRPortFaultCommitted.
