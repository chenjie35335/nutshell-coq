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
From NutFixed Require Import CSRPortIRQMachineHistory CSRPortIRQMachineStep CSRPortIRQPolicy
 CSRPortPhysical CSRPortStored CSRPortHistoryUpdate.
Module CSRPortIRQMachineEvidence.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortPhysical.CSRPortPhysical CSRPortIRQPolicy.CSRPortIRQPolicy.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Pair.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem shaped :
 CSRPortStored.CSRPortStored.prior RSie p1 (Some s0) s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortIRQMachineStep.CSRPortIRQMachineStep.sources y ->
 machine (CSRPortData.CSRPortData.read x 76585%num) /\
 machine (CSRPortData.CSRPortData.read x 76587%num).
Proof.
 move=> Inv WB Warm [A B].
 have E:=CSRPortStored.CSRPortStored.linked v w u RSie Inv Warm WB.
 have P:=CSRPortStored.CSRPortStored.linked v w u RSip Inv Warm WB.
 have SU:=PCPortRegisters.PCPortRegisters.snap u.
 have L:=Logic.eq_trans (current SU RSie) E.
 have R:=Logic.eq_trans (current SU RSip) P.
 split.
 - exact (eq_ind _ machine A _ L).
 exact (eq_ind _ machine B _ R).
Qed.
End Pair.
Print Assumptions shaped.
End CSRPortIRQMachineEvidence.
