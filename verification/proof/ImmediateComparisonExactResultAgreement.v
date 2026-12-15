From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Connections DUTAdd64Types DUTAdd64OutputTypes.
From NutProof Require DUTComparisonViewOutput ImmediateComparisonActualResultAgreement.
Module ImmediateComparisonExactResultAgreement.


Lemma operand_widths {choices phase previous inputs states}(dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 size(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=64 /\size(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut))=64.
Proof.
 have LT:=DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type dut 41619%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have RT:=DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type dut 41618%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have LC:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections dut 41619%num(@Eref VarOrder.T 41415%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have RC:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections dut 41618%num(@Eref VarOrder.T 41413%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 exact(conj(add64_connection_width _ _ _ _ _ _ _ _ LC LT)(add64_connection_width _ _ _ _ _ _ _ _ RC RT)).
Qed.
Theorem signed_result {choices phase previous inputs states refphase refprevious refinputs refstates}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 2 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 34642%num(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Function Left Right. have[LeftSize _]:=operand_widths dut.
 apply(ImmediateComparisonActualResultAgreement.ImmediateComparisonActualResultAgreement.signed_result dut reference Function).
 - by rewrite -Left -LeftSize low_size.
 - exact Right.
Qed.
Print Assumptions signed_result.
Theorem unsigned_result {choices phase previous inputs states refphase refprevious refinputs refstates}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices refphase refprevious refinputs refstates):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=from_nat 7 3 ->
 Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 34567%num(ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 move=>Function Left Right. have[LeftSize _]:=operand_widths dut.
 apply(ImmediateComparisonActualResultAgreement.ImmediateComparisonActualResultAgreement.unsigned_result dut reference Function).
 - by rewrite -Left -LeftSize low_size.
 - exact Right.
Qed.
Print Assumptions unsigned_result.
End ImmediateComparisonExactResultAgreement.
