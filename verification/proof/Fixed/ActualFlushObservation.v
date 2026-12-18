From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutFixed Require Import ActualCommitPipeline.
From NutFixed Require Import ActualReferenceCommit ActualEXFlush.
Module ActualFlushObservation.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem quiet {choices p0 p1 p2 p3 older i0 s0 i1 s1 i2 s2 i3 s3}
 (v:edge_view choices p0 older i0 s0)(w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2)(z:edge_view choices p3 s2 i3 s3):
 is_zero(Store.acc 8981%num(lane_store v))=false ->Store.acc 11610%num(lane_store z)=[::false].
Proof.
 move=> Flush. have NoLaunch:=ActualEXFlush.ActualEXFlush.no_launch v w Flush.
 rewrite(ActualReferenceCommit.ActualReferenceCommit.pipeline w u z)NoLaunch !andbF. reflexivity.
Qed.
Theorem observed {choices p0 p1 p2 p3 older i0 s0 i1 s1 i2 s2 i3 s3}
 (v:edge_view choices p0 older i0 s0)(w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2)(z:edge_view choices p3 s2 i3 s3):
 is_zero(Store.acc 11610%num(lane_store z))=false ->is_zero(Store.acc 8981%num(lane_store v))=true.
Proof.
 move=> Active. case Flush:(is_zero(Store.acc 8981%num(lane_store v))); first reflexivity.
 rewrite(quiet v w u z Flush)in Active. discriminate Active.
Qed.
Print Assumptions quiet.
Print Assumptions observed.
End ActualFlushObservation.
