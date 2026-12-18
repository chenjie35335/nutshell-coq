From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
Module RFJointHazardCommit.
Import EventPortCommit.EventPortCommit.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters.
Lemma typed: check_wire S.table S.base 8321%num 1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Theorem clear {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 is_zero (Store.acc 8920%num (lane_store v))=true.
Proof.
 move=> Active. have A:=typed.
 have En:=from_reference (PCPortRegisters.PCPortRegisters.snap u) Active.
 have M:=live w ValidCommit u (wire (PCPortRegisters.PCPortRegisters.snap w) _ _ A) En.
 cbn [data lane_store] in M.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ wb_valid) in M.
 have [T V]:=valid_mux (PCPortRegisters.PCPortRegisters.snap v).
 have D:=live v ValidWB w T (unfit _ _ (unfit _ _ M)).
 cbn [data lane_store] in D. rewrite V in D.
 have G:=csr_valid (PCPortRegisters.PCPortRegisters.snap v).
 have [Clear Fire]:=decompose _ _ D.
 exact Clear.
Qed.
Print Assumptions clear.
End RFJointHazardCommit.
