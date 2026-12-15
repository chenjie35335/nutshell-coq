From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMImmediateArithmeticCapture          .
From NutProof Require ReferenceLUIThreeViewFields ReferenceSLTIThreeViewIndices ReferenceSLTIUThreeViewIndices ReferenceSLLIThreeViewFields ReferenceSRLIThreeViewFields ReferenceSRAIThreeViewFields ReferenceSLLIWThreeViewFields ReferenceSRLIWThreeViewFields ReferenceSRAIWThreeViewFields ReferenceSLLIWUnblocked ReferenceSRLIWUnblocked ReferenceSRAIWUnblocked.

Module IMImmediateArithmeticReferenceViews.



Theorem selected_pattern choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)op:
 is_zero(Store.acc(IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.pattern op(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)).
Proof. destruct op;move=>Selected.
 - exact(ReferenceLUIThreeViewFields.ReferenceLUIThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSLTIThreeViewIndices.ReferenceSLTIThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSLTIUThreeViewIndices.ReferenceSLTIUThreeViewIndices.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSLLIThreeViewFields.ReferenceSLLIThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSRLIThreeViewFields.ReferenceSRLIThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - exact(ReferenceSRAIThreeViewFields.ReferenceSRAIThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected).
 - have[_[Accept _]]:=ReferenceSLLIWUnblocked.ReferenceSLLIWUnblocked.active_instruction reference Selected.
   exact(ReferenceSLLIWThreeViewFields.ReferenceSLLIWThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected Accept).
 - have[_[Accept _]]:=ReferenceSRLIWUnblocked.ReferenceSRLIWUnblocked.active_instruction reference Selected.
   exact(ReferenceSRLIWThreeViewFields.ReferenceSRLIWThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected Accept).
 - have[_[Accept _]]:=ReferenceSRAIWUnblocked.ReferenceSRAIWUnblocked.active_instruction reference Selected.
   exact(ReferenceSRAIWThreeViewFields.ReferenceSRAIWThreeViewFields.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference Selected Accept).
Qed.
End IMImmediateArithmeticReferenceViews.
