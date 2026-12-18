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
From NutFixed Require Import CSRPortGuardShapeHistory CSRPortGuardShapeStep CSRPortReserved CSRPortGuardShape
 CSRPortPhysical CSRPortStored CSRPortHistoryUpdate.
Module CSRPortGuardShapeEvidence.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortPhysical.CSRPortPhysical CSRPortReserved.CSRPortReserved CSRPortGuardShape.CSRPortGuardShape.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Pair.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem shaped :
 CSRPortStored.CSRPortStored.prior RMtvec p1 (Some s0) s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortGuardShapeStep.CSRPortGuardShapeStep.sources y ->
 shape vec_mask (CSRPortData.CSRPortData.read x 76595%num) /\
 shape irq_mask (CSRPortData.CSRPortData.read x 76589%num) /\
 shape exc_mask (CSRPortData.CSRPortData.read x 76591%num).
Proof.
 move=> Inv WB Warm [A [B D]].
 have SU:=PCPortRegisters.PCPortRegisters.snap u.
 split;last split.
 - have E:=CSRPortStored.CSRPortStored.linked v w u RMtvec Inv Warm WB.
   have L:=Logic.eq_trans (current SU RMtvec) E.
   exact (eq_ind _ (shape vec_mask) A _ L).
 - have E:=CSRPortStored.CSRPortStored.linked v w u RMideleg Inv Warm WB.
   have L:=Logic.eq_trans (current SU RMideleg) E.
   exact (eq_ind _ (shape irq_mask) B _ L).
 - have E:=CSRPortStored.CSRPortStored.linked v w u RMedeleg Inv Warm WB.
   have L:=Logic.eq_trans (current SU RMedeleg) E.
   exact (eq_ind _ (shape exc_mask) D _ L).
Qed.
End Pair.
Print Assumptions shaped.
End CSRPortGuardShapeEvidence.
