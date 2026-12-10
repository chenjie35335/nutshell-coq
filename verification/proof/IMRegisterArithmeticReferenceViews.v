From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMRegisterArithmeticCapture ReferenceSUBThreeViewIndices ReferenceSLTThreeViewIndices ReferenceSLTUThreeViewIndices ReferenceSLLThreeViewIndices ReferenceSRLThreeViewIndices ReferenceSRAThreeViewIndices ReferenceSUBWThreeViewIndices ReferenceSLLWThreeViewIndices ReferenceSRLWThreeViewIndices ReferenceSRAWThreeViewIndices.
Module IMRegisterArithmeticReferenceViews.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module I:=IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.
Theorem selected_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (dut:V.edge_view choices p0 older i0 s0)(middle:V.edge_view choices p1 s0 i1 s1)(reference:V.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(I.guard op)(A.lane_store reference))=false ->I.pattern op(Store.acc 7678%num(A.lane_store dut)).
Proof. destruct op;move=>Selected.
 - exact(ReferenceSUBThreeViewIndices.ReferenceSUBThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSLTThreeViewIndices.ReferenceSLTThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSLTUThreeViewIndices.ReferenceSLTUThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSLLThreeViewIndices.ReferenceSLLThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSRLThreeViewIndices.ReferenceSRLThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSRAThreeViewIndices.ReferenceSRAThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSUBWThreeViewIndices.ReferenceSUBWThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSLLWThreeViewIndices.ReferenceSLLWThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSRLWThreeViewIndices.ReferenceSRLWThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSRAWThreeViewIndices.ReferenceSRAWThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
Qed.
End IMRegisterArithmeticReferenceViews.
