From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require DUTComparisonViewOutput ReferenceComparisonActualArithmetic.
Module ComparisonActualResultAgreement.


(* Arithmetic composition only; actual same-owner operands must be supplied
   by the earlier-phase RF induction, never assumed as an environment. *)
Theorem signed_result {choices phase previous inputs states refphase refprevious refinputs refstates}
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 2 ->
 Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 64(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 33823%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Function Left Right.
 have DUT:=DUTComparisonViewOutput.DUTComparisonViewOutput.actual_output dut 2 ltac:(cbn[List.In];tauto) Function.
 have Ref:=ReferenceComparisonActualArithmetic.ReferenceComparisonActualArithmetic.signed_value reference.
 by rewrite DUT Ref Left Right.
Qed.
Print Assumptions signed_result.
Theorem unsigned_result {choices phase previous inputs states refphase refprevious refinputs refstates}
 (dut:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 3 ->
 Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=low 64(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)) ->
 Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 33745%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Function Left Right.
 have DUT:=DUTComparisonViewOutput.DUTComparisonViewOutput.actual_output dut 3 ltac:(cbn[List.In];tauto) Function.
 have Ref:=ReferenceComparisonActualArithmetic.ReferenceComparisonActualArithmetic.unsigned_value reference.
 by rewrite DUT Ref Left Right.
Qed.
Print Assumptions unsigned_result.
End ComparisonActualResultAgreement.
