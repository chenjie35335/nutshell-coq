From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution CSRPortData CSRPortPlainRead CSRPortAnchors
 CSRPortPhysical CSRPortStored CSRPortPCTrapStored CSRPortPCTrapTarget CSRPortPCTrapReference ActualEdgeSnapshot.
Module CSRPortPCTrapAnchor.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortPCTrapStored.CSRPortPCTrapStored CSRPortPCTrapTarget.CSRPortPCTrapTarget
 CSRPortPCTrapReference.CSRPortPCTrapReference.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Definition previous:Prop:=if is_zero (Store.acc 77999%num x)
 then CSRPortStored.CSRPortStored.prior CSRPortPhysical.CSRPortPhysical.RMtvec p1 (Some s0) s1 /\
   CSRPortData.CSRPortData.active x 76042%num=false
 else CSRPortAnchors.CSRPortAnchors.prior p1 s0 s1.
Theorem actual:
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 delegated x z ->previous ->low 39 (vector x)=low 39 (reference z).
Proof.
 move=> Eval Same Prior. apply (paired (ActualEdgeSnapshot.snap u) x Same).
 unfold previous in Prior. unfold link. case:(is_zero (Store.acc 77999%num x)) in Prior |- *.
 - exact (CSRPortStored.CSRPortStored.linked v w u CSRPortPhysical.CSRPortPhysical.RMtvec (proj1 Prior) (proj2 Prior) Eval).
 exact (CSRPortAnchors.CSRPortAnchors.linked v w u Prior Eval CSRPortPlainRead.CSRPortPlainRead.STVec).
Qed.
End Edges.
Print Assumptions actual.
End CSRPortPCTrapAnchor.
