From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require DUTComparisonViewOutput ReferenceImmediateComparisonActualArithmetic.
Module ImmediateComparisonActualResultAgreement.


(* Arithmetic composition only; actual same-owner operands must be supplied
   by the earlier-phase RF induction, never assumed as an environment. *)
Theorem signed_result {choices phase previous inputs states refphase refprevious refinputs refstates}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 2 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 64(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 34642%num(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Function Left Right.
 have DUT:=DUTComparisonViewOutput.DUTComparisonViewOutput.actual_output dut 2 ltac:(cbn[List.In];tauto) Function.
 have Ref:=ReferenceImmediateComparisonActualArithmetic.ReferenceImmediateComparisonActualArithmetic.signed_value reference.
 by rewrite DUT Ref Left Right.
Qed.
Print Assumptions signed_result.
Theorem unsigned_result {choices phase previous inputs states refphase refprevious refinputs refstates}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 3 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 64(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 34567%num(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Function Left Right.
 have DUT:=DUTComparisonViewOutput.DUTComparisonViewOutput.actual_output dut 3 ltac:(cbn[List.In];tauto) Function.
 have Ref:=ReferenceImmediateComparisonActualArithmetic.ReferenceImmediateComparisonActualArithmetic.unsigned_value reference.
 by rewrite DUT Ref Left Right.
Qed.
Print Assumptions unsigned_result.
End ImmediateComparisonActualResultAgreement.
